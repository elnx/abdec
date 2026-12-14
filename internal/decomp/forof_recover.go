package decomp

// recoverForOf recognizes ArkTS iterator/property-enumeration loops.
// The default keeps the existing loop shape.
func (d *dctx) recoverForOf(st Stmt) Stmt { return st }
