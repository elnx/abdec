package decomp

// recoverFor recognizes a classic for loop from a recovered while/do-while.
// The default keeps the existing loop shape.
func (d *dctx) recoverFor(st Stmt) Stmt { return st }
