function* gen2(a: any): any {
  let x = yield a;
  try {
    let y = yield (x + 1);
    return y;
  } catch (e) {
    yield e;
    return 2;
  }
}
async function af2(a: any): Promise<any> {
  let x = await a;
  let y = await (x + 1);
  try {
    await foo();
  } catch (e) {
    console.log(e);
  }
  return y;
}
