#!/usr/bin/env python3
"""Generate internal/isa/table_gen.go from the ArkCompiler isa.yaml.

The generated table is committed so `go build` never needs Python or YAML.
Usage:
    python3 tools/genisa.py /path/to/isa.yaml > internal/isa/table_gen.go
"""

import json
import re
import sys

import yaml

KIND_REG = 0
KIND_IMM = 1
KIND_ID = 2


DIRS = {"in": "DirIn", "out": "DirOut", "inout": "DirInOut"}


def parse_operand(text):
    """Parse `imm:u8`, `v1:in:top`, `string_id`, ... into (name, type, dir).

    The optional middle token of a three-part operand is its access direction;
    isa.yaml only annotates directions where the pseudo code cannot be inferred
    from the mnemonic, so an unannotated operand becomes DirNone.
    """
    parts = text.split(":")
    if len(parts) == 1:
        return parts[0], "none", "DirNone"
    if len(parts) == 2:
        return parts[0], parts[1], "DirNone"
    if len(parts) != 3:
        raise ValueError("bad operand %r" % text)
    if parts[1] not in DIRS:
        raise ValueError("bad operand direction in %r" % text)
    return parts[0], parts[2], DIRS[parts[1]]


def field_name(op_name, id_count, id_pos):
    if op_name.endswith("id"):
        if id_count == 1:
            return "id"
        return "id%d" % id_pos
    return op_name


def parse_format(fmt):
    prefixed = fmt.startswith("pref_")
    body = fmt[5:] if prefixed else fmt
    if body.startswith("op_"):
        body = body[3:]
    offset = 16 if prefixed else 8
    fields = {}
    if body != "none":
        parts = body.split("_")
        if len(parts) % 2:
            raise ValueError("bad format %r" % fmt)
        for i in range(0, len(parts), 2):
            name, width = parts[i], int(parts[i + 1])
            fields[name] = (offset, width)
            offset += width
    if offset % 8:
        raise ValueError("format %s is not byte aligned" % fmt)
    return prefixed, offset // 8, fields


def parse_format_name(fmt):
    # Keep the encoding-independent operand order available for diagnostics.
    body = fmt[5:] if fmt.startswith("pref_") else fmt
    if body.startswith("op_"):
        body = body[3:]
    return body.split("_")[0::2]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        doc = yaml.safe_load(f)

    prefixes = {p["name"]: p["opcode_idx"] for p in doc["prefixes"]}
    rows = []
    seen = {}

    for group in doc["groups"]:
        gprops = set(group.get("properties") or [])
        for insn in group.get("instructions") or []:
            sig = insn["sig"]
            mnemonic = sig.split(" ", 1)[0]
            acc = insn.get("acc", "none")
            props = gprops | set(insn.get("properties") or [])
            prefix = insn.get("prefix")
            formats = insn.get("format") or []
            opcodes = insn.get("opcode_idx") or []
            if not opcodes:
                continue
            if len(opcodes) != len(formats):
                raise ValueError("opcode/format mismatch in %s" % sig)

            # Explicit operands in signature order.
            sig_ops = []
            if " " in sig:
                for token in sig.split(" ", 1)[1].split(", "):
                    name, typ, dir = parse_operand(token)
                    sig_ops.append((name, typ, dir))
            id_count = sum(1 for n, _, _ in sig_ops if n.endswith("id"))
            id_pos = 0

            for opcode, fmt in zip(opcodes, formats):
                prefixed, size, fields = parse_format(fmt)
                ops = []
                id_pos = 0
                for name, typ, dir in sig_ops:
                    if name.endswith("id"):
                        id_pos += 1
                        fname = field_name(name, id_count, id_pos)
                        kind = KIND_ID
                    elif name == "imm" or name.startswith("imm"):
                        fname = name
                        kind = KIND_IMM
                    elif name == "v" or re.fullmatch(r"v\d+", name):
                        fname = name
                        kind = KIND_REG
                    else:
                        raise ValueError("unknown operand %r in %s" % (name, sig))
                    if fname not in fields:
                        raise ValueError("field %r not in %s (%s)" % (fname, fmt, sig))
                    off, width = fields[fname]
                    idkind = ""
                    if name.endswith("id"):
                        idkind = name[:-3] if name != "id" else ""
                    ops.append((kind, typ, off, width, name, idkind, dir))

                used = set()
                for name, _, _ in sig_ops:
                    used.add(field_name(name, id_count, 0))
                # Verify all encoded fields were assigned to an operand.
                for fname in fields:
                    if fname.startswith("id"):
                        continue
                    if fname not in [o[4] for o in ops]:
                        raise ValueError("format field %r unused in %s" % (fname, sig))

                if prefix:
                    key = (prefixes[prefix] << 8) | opcode
                else:
                    key = opcode
                if key in seen:
                    raise ValueError(
                        "opcode 0x%x reused: %s (%s) and %s (%s)"
                        % (key, seen[key][0], seen[key][1], mnemonic, fmt)
                    )
                seen[key] = (mnemonic, fmt)
                rows.append(
                    dict(
                        key=key,
                        mnemonic=mnemonic,
                        acc=acc,
                        size=size,
                        ops=ops,
                        jump="jump" in props,
                        cond="conditional" in props,
                        ret="return" in props,
                        fmt=fmt,
                    )
                )

    rows.sort(key=lambda r: r["key"])

    out = []
    out.append("// Code generated by tools/genisa.py; DO NOT EDIT.")
    out.append("// Source: arkcompiler/runtime_core/isa/isa.yaml")
    out.append("")
    out.append("package isa")
    out.append("")
    out.append("type AccEffect uint8")
    out.append("")
    out.append("const (")
    out.append("\tAccNone AccEffect = iota")
    out.append("\tAccIn")
    out.append("\tAccOut")
    out.append("\tAccInOut")
    out.append(")")
    out.append("")
    out.append("type OperandKind uint8")
    out.append("")
    out.append("const (")
    out.append("\tReg OperandKind = iota")
    out.append("\tImm")
    out.append("\tID")
    out.append(")")
    out.append("")
    out.append("// Operand describes one encoded field in an instruction.")
    out.append("// Offset is a bit offset from the start of the instruction.")
    out.append("type Operand struct {")
    out.append("\tKind   OperandKind")
    out.append("\tType   string")
    out.append("\tName   string")
    out.append("\tIDKind string // string, method, literalarray, or empty")
    out.append("\tDir    OpDir  // in/out direction; DirNone means unspecified")
    out.append("\tOffset uint8")
    out.append("\tWidth  uint8")
    out.append("}")
    out.append("")
    out.append("// Insn describes one concrete opcode encoding.")
    out.append("type Insn struct {")
    out.append("\tKey      uint16")
    out.append("\tMnemonic string")
    out.append("\tFormat   string")
    out.append("\tAcc      AccEffect")
    out.append("\tSize     uint8")
    out.append("\tOperands []Operand")
    out.append("\tJump     bool")
    out.append("\tCond     bool")
    out.append("\tReturn   bool")
    out.append("}")
    out.append("")
    out.append("var Table = map[uint16]*Insn{")
    for r in rows:
        accmap = {
            "none": "AccNone",
            "in:top": "AccIn",
            "in:any": "AccIn",
            "in:ref": "AccIn",
            "out:top": "AccOut",
            "out:any": "AccOut",
            "out:ref": "AccOut",
            "inout:top": "AccInOut",
            "inout:any": "AccInOut",
            "inout:ref": "AccInOut",
        }
        acc = accmap.get(r["acc"])
        if acc is None:
            if r["acc"].startswith("inout"):
                acc = "AccInOut"
            elif r["acc"].startswith("out"):
                acc = "AccOut"
            elif r["acc"].startswith("in"):
                acc = "AccIn"
            else:
                raise ValueError("unknown acc %r" % r["acc"])
        ops = []
        for kind, typ, off, width, name, idkind, dir in r["ops"]:
            k = {KIND_REG: "Reg", KIND_IMM: "Imm", KIND_ID: "ID"}[kind]
            ops.append(
                "{Kind:%s,Type:%s,Name:%s,IDKind:%s,Dir:%s,Offset:%d,Width:%d}"
                % (
                    k,
                    json.dumps(typ),
                    json.dumps(name),
                    json.dumps(idkind),
                    dir,
                    off,
                    width,
                )
            )
        out.append(
            "\t0x%04x: &Insn{Key:0x%04x,Mnemonic:%s,Format:%s,Acc:%s,Size:%d,Operands:[]Operand{%s},Jump:%s,Cond:%s,Return:%s},"
            % (
                r["key"],
                r["key"],
                json.dumps(r["mnemonic"]),
                json.dumps(r["fmt"]),
                acc,
                r["size"],
                ",".join(ops),
                "true" if r["jump"] else "false",
                "true" if r["cond"] else "false",
                "true" if r["ret"] else "false",
            )
        )
    out.append("}")
    out.append("")
    out.append("// MaxSize is the largest encoded instruction size in bytes.")
    out.append("const MaxSize = %d" % max(r["size"] for r in rows))
    out.append("")
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    main()
