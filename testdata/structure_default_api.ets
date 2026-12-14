// Decompiled by abdec from structure_default_api.abc (abc 12.0.2.0)
// Original source: entry/src/main/ets/_GLOBAL.ets
// Best-effort reconstruction; the output is not guaranteed to compile.

// record: L_GLOBAL; (0x1e8)
export class _GLOBAL {
  static create(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    let $lex0_0: any;
    return new $lex0_0();
  }

  static format(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    return a2.title;
  }

  static summary(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    return a2.title;
  }

  static category(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    return "model";
  }

  static nickname(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    return a2.title;
  }

  static BetaModel(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    a2.title = "beta";
    return a2;
  }

  static betaHelper(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2], a3 = args[3];
    return 7 * a3;
  }

  static nickname_2(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2], a3 = args[3];
    a2.title = a3;
    return;
  }

}

function $moduleMain(...args: any[]): any {
    let a0 = args[0], a1 = args[1], a2 = args[2];
    let $module: any;
    $module[1] = betaHelper;
    $module[2] = 7;
    $module[0] = BetaModel;
    return;
}

