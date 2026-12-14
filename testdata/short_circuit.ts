function andRet(a: any, b: any): any { return a && b; }
function orRet(a: any, b: any): any { return a || b; }
function andAssign(a: any, b: any): any { let x = a && b; return x; }
function orAssign(a: any, b: any): any { let x = a || b; return x; }
function andIf(a: any, b: any): any { if (a && b) { return 1; } return 0; }
function orIf(a: any, b: any): any { if (a || b) { return 1; } return 0; }
function andCall(a: any, b: any): any { return a && b(); }
function orCall(a: any, b: any): any { return a || b(); }
