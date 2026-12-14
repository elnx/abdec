// Decompiled by abdec from structure_default_api.abc (abc 12.0.2.0)
// Original source: entry/src/main/ets/_GLOBAL.ets
// Best-effort reconstruction; the output is not guaranteed to compile.

// record: L_GLOBAL; (0x1e8)
export class _GLOBAL {
  create(...args: any[]): any {
    // source: structure_beta.ts:14
    let a0 = args[0], a1 = args[1], a2 = args[2];
    let $lex0_0 = undefined;
    return new $lex0_0();
  }

  format(...args: any[]): any {
    // source: structure_beta.ts:10
    let a0 = args[0], a1 = args[1];
    return this.title;
  }

  summary(...args: any[]): any {
    // source: structure_beta.ts:26
    let a0 = args[0], a1 = args[1];
    return this.title;
  }

  category(...args: any[]): any {
    // source: structure_beta.ts:30
    let a0 = args[0], a1 = args[1], a2 = args[2];
    return "model";
  }

  nickname(...args: any[]): any {
    // source: structure_beta.ts:18
    let a0 = args[0], a1 = args[1];
    return this.title;
  }

  BetaModel(...args: any[]): any {
    // source: structure_beta.ts:7
    let a0 = args[0], a1 = args[1];
    this.title = "beta";
    return this;
  }

  betaHelper(...args: any[]): any {
    // source: structure_beta.ts:3
    let a0 = args[0], a1 = args[1], a2 = args[2], a3 = args[3];
    return 7 * a3;
  }

  nickname_2(...args: any[]): any {
    // source: structure_beta.ts:22
    let a0 = args[0], a1 = args[1], a3 = args[3];
    this.title = a3;
    return;
  }

}

function $moduleMain(...args: any[]): any {
    // source: structure_beta.ts:6
    let a0 = args[0], a1 = args[1], a2 = args[2];
    let $module: any;
    $module[1] = betaHelper;
    $module[2] = 7;
    try {
    } catch ($exception: any) {
      throw $exception;
    }
    $module[0] = BetaModel;
    return;
}
