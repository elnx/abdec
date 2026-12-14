function makeAdder(base: number) {
  let calls = 0;
  return function add(x: number) {
    calls += 1;
    return base + x + calls;
  };
}

export function run(): number {
  const add = makeAdder(10);
  return add(5);
}
