function risky(x: number): number {
  try {
    if (x < 0) throw "neg";
    return x + 1;
  } catch (e) {
    return -1;
  } finally {
    x = 0;
  }
}
function nested(o: any): any {
  try {
    try { return o.a(); } catch (e) { return o.b(); }
  } catch (e2) {
    return o.c();
  }
}
function cont(x: number): number {
  try {
    x = x + 1;
  } catch (e) {
    return -1;
  }
  return x * 2;
}
