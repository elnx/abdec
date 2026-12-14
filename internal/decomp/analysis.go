package decomp

// methodFeatures summarizes method-level properties derived from the decoded
// CFG. It is the shared analysis layer used by lowering and symbol passes so
// they do not each rescan or re-decode the bytecode independently.
type methodFeatures struct {
	// Generator is set when the method contains generator state opcodes.
	Generator bool
	// Async is set when the method contains async function opcodes.
	Async bool
	// SuspendPoints is the number of suspendgenerator instructions.
	SuspendPoints int
	// HasLexEnv is set when the method creates or accesses a lexical
	// environment.
	HasLexEnv bool
}

// classifier opcode groups used by classifyCFG.
var (
	generatorOpcodes = map[string]bool{
		"suspendgenerator":        true,
		"resumegenerator":         true,
		"getresumemode":           true,
		"creategeneratorobj":      true,
		"createasyncgeneratorobj": true,
	}
	asyncOpcodes = map[string]bool{
		"asyncfunctionenter":         true,
		"asyncfunctionawaituncaught": true,
		"asyncfunctionresolve":       true,
		"asyncfunctionreject":        true,
	}
	lexOpcodes = map[string]bool{
		"newlexenv":         true,
		"newlexenvwithname": true,
		"ldlexvar":          true,
		"stlexvar":          true,
	}
)

// classifyCFG derives method-level features once from the CFG instructions.
// Prefixes (wide./deprecated.) are normalized by baseMnemonic.
func classifyCFG(c *cfg) methodFeatures {
	var f methodFeatures
	if c == nil {
		return f
	}
	for i := range c.blocks {
		for j := range c.blocks[i].insts {
			in := &c.blocks[i].insts[j]
			if in.Insn == nil {
				continue
			}
			m := baseMnemonic(in.Insn.Mnemonic)
			switch {
			case generatorOpcodes[m]:
				f.Generator = true
				if m == "suspendgenerator" {
					f.SuspendPoints++
				}
			case asyncOpcodes[m]:
				f.Async = true
			case lexOpcodes[m]:
				f.HasLexEnv = true
			}
		}
	}
	return f
}

// isGeneratorMethod reports whether the current method lowered generator
// state-machine opcodes. The flag is fixed when the dctx is created.
func (d *dctx) isGeneratorMethod() bool { return d.features.Generator }

// isAsyncMethod reports whether the current method lowered async state-machine
// opcodes. The flag is fixed when the dctx is created.
func (d *dctx) isAsyncMethod() bool { return d.features.Async }
