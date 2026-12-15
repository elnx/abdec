declare function log(value: any): void;

function cleanupProbe(x: any): any {
  let result: any = x;
  try {
    if (x) {
      result = log("work");
    }
  } catch (e) {
    result = log("caught");
  } finally {
    log("cleanup");
  }
  return result;
}

function finallyReturnProbe(x: any): any {
  try {
    if (x) {
      return log("work");
    }
    return x;
  } catch (e) {
    return log("caught");
  } finally {
    log("cleanup");
  }
}
