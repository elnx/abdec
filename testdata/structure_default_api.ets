// Decompiled by abdec from structure_default_api.abc (abc 12.0.2.0)
// Original source: entry/src/main/ets/_GLOBAL.ets
// Best-effort reconstruction; the output is not guaranteed to compile.

// record: L_GLOBAL; (0x1e8)
export class _GLOBAL {
  create(...args: any[]): BetaModel {
    // source: structure_beta.ts:14
    return new BetaModel();
  }

  format(...args: any[]): any {
    // source: structure_beta.ts:10
    return this.title;
  }

  summary(...args: any[]): any {
    // source: structure_beta.ts:26
    return this.title;
  }

  category(...args: any[]): string {
    // source: structure_beta.ts:30
    return "model";
  }

  nickname(...args: any[]): any {
    // source: structure_beta.ts:18
    return this.title;
  }

  BetaModel(...args: any[]): any {
    // source: structure_beta.ts:7
    this.title = "beta";
    return this;
  }

  betaHelper(...args: any[]): number {
    // source: structure_beta.ts:3
    let a3 = args[3];
    return 7 * a3;
  }

  nickname_2(...args: any[]): any {
    // source: structure_beta.ts:22
    let a3 = args[3];
    this.title = a3;
    return;
  }

}

function $moduleMain(...args: any[]): any {
    // source: structure_beta.ts:6
    let $module: any;
    $module[1] = betaHelper;
    $module[2] = 7;
    // catch (any) elided: protected range emitted no statements
    $module[0] = BetaModel;
    return;
}
