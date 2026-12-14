import * as ns from './m';
function big(): any { return 12345678901234567890n; }
function bool(a: any, b: any): any { return a ? b : 1; }
function del(o: any, k: any): any { return delete o[k]; }
function proto(o: any): any { return { __proto__: o }; }
export function nsUse(): any { return ns.x; }
export function dyn(): any { return import('./m'); }
function copy(o: any): any { return { ...o }; }
