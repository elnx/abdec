function sum(a: number[], n: number): number {
  let s = 0;
  for (let i = 0; i < n; i++) { s += a[i]; }
  return s;
}
function each(a: number[]): number {
  let s = 0;
  for (const v of a) { s += v; }
  return s;
}
function keys(o: Record<string, number>): number {
  let s = 0;
  for (const k in o) { s += o[k]; }
  return s;
}
function pick(x: number): string {
  switch (x) {
    case 1: return "one";
    case 2: return "two";
    default: return "other";
  }
}
