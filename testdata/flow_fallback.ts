function labeled(a: number, b: number): number {
  let n = 0;
  outer: for (;;) {
    for (;;) {
      if (a) {
        n++;
        continue outer;
      }
      if (b) {
        break outer;
      }
      n--;
    }
  }
  return n;
}

function switchLoop(a: number): number {
  let n = 0;
  while (n < 20) {
    switch (a & 3) {
      case 0:
        n++;
        continue;
      case 1:
        n += 2;
        break;
      default:
        n += 3;
    }
    if (n > 15) {
      break;
    }
  }
  return n;
}
