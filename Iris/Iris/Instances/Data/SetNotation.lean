/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
-/
module

public import Iris.Init

@[expose] public section

namespace Iris.Instances.Data

class Disjoint (α : Type u) where
  disjoint : α → α → Prop
scoped infix:60 " || " => Disjoint.disjoint

end Iris.Instances.Data
