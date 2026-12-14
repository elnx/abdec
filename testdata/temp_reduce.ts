function pureChain(a: any, b: any): any {
  let x = a + 1;
  let y = x * 2;
  return y;
}
function diamond(a: any, b: any): any {
  return a ? b : 1;
}
function accCond(a: any): any {
  let x = !a;
  if (x) {
    return 1;
  }
  return x;
}
async function awaitUse(a: any): Promise<any> {
  let t = await a();
  return t;
}
function callUse(a: any): any {
  let t = a();
  return t;
}
function deadPure(a: any): any {
  let x = a + 1;
  return 0;
}
function deadCall(a: any): any {
  a();
  return 0;
}
