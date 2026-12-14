// Decompiled by abdec from structure_default_api.abc (abc 12.0.2.0)
// Original source: entry/src/main/ets/_GLOBAL.ets
// Best-effort reconstruction; the output is not guaranteed to compile.

// record: L_GLOBAL; (0x1e8)
export class _GLOBAL {
  create(...args: any[]): any {
    let $lex0_0: any;
    return new $lex0_0();
  }

  format(...args: any[]): any {
    let a2: any;
    return a2.title;
  }

  summary(...args: any[]): any {
    let a2: any;
    return a2.title;
  }

  category(...args: any[]): any {
    return "model";
  }

  nickname(...args: any[]): any {
    let a2: any;
    return a2.title;
  }

  BetaModel(...args: any[]): any {
    let a2: any;
    a2.title = "beta";
    return a2;
  }

  betaHelper(...args: any[]): any {
    let a3: any;
    return 7 * a3;
  }

  nickname_2(...args: any[]): any {
    let a2: any, a3: any;
    a2.title = a3;
    return;
  }

}

function $moduleMain(...args: any[]): any {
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

