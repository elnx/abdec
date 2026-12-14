function spread(a: any[], b: any): any { return [...a, b]; }
function apply(f: any, a: any[]): any { return f.apply(null, a); }
function call(f: any, ...a: any[]): any { return f(...a); }
class A { constructor(x: any) {} }
class B extends A { constructor(a: any[]) { super(...a); } }
function keys(o: any): any { let r: any[] = []; for (const k in o) { r.push(k); } return r; }
function values(a: any[]): any { let r: any[] = []; for (const v of a) { r.push(v); } return r; }
function unmapped(): any { return arguments; }
