class Point {
  x: number = 0;
  y: number = 0;

  constructor(x: number, y: number) {
    "use sendable";
    this.x = x;
    this.y = y;
  }

  static instance: Point = new Point(1, 2);

  static origin(): Point {
    return Point.instance;
  }

  sum(): number {
    return this.x + this.y;
  }
}

export default Point;
