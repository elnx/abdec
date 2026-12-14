function* gen(): any { yield 1; yield 2; }
async function af(): Promise<number> { await foo(); return 1; }
function f(): any { let x = gen(); return x.next(); }
