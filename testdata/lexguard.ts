function outer() {
  let captured = 1;
  return function inner() {
    return captured;
  };
}

export function use(): number {
  return outer()();
}
