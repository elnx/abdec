// Decompiled by abdec from structure_default_api.abc (abc 12.0.2.0)
// Original source: entry/src/main/ets/_GLOBAL.ets
// Best-effort reconstruction; the output is not guaranteed to compile.

// record: L_GLOBAL; (0x1e8)
export class _GLOBAL {
  title: string;

  create(): BetaModel {
    // source: structure_beta.ts:14
    return new BetaModel();
  }

  format(): string {
    // source: structure_beta.ts:10
    return this.title;
  }

  summary(): string {
    // source: structure_beta.ts:26
    return this.title;
  }

  category(): string {
    // source: structure_beta.ts:30
    return "model";
  }

  nickname(): string {
    // source: structure_beta.ts:18
    return this.title;
  }

  BetaModel(): any {
    // source: structure_beta.ts:7
    this.title = "beta";
    return this;
  }

  betaHelper(arg0: any): number {
    // source: structure_beta.ts:3
    return arg0 * 7;
  }

  nickname_2(arg0: any): void {
    // source: structure_beta.ts:22
    this.title = arg0;
    return;
  }

}

function $moduleMain(): void {
    // source: structure_beta.ts:6
    let $module: any;
    $module[1] = betaHelper;
    $module[2] = 7;
    // catch (any) elided: protected range emitted no statements
    $module[0] = BetaModel;
    return;
}
