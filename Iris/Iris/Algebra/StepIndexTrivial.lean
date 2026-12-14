/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergei Stepanenko
-/
module

public import Iris.Algebra.StepIndex

@[expose] public section

namespace Iris

/-- No step-indexing: `()` is the only index. -/
-- @[rocq_alias unitSI, rocq_alias unit_sidx_mixin]
instance unitSIdx : SIdx Unit where
  lt _ _ := False
  le _ _ := True
  zero := ()
  lt_trans h := h.elim
  lt_wf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  lt_trichotomyT _ _ := .inr (.inl rfl)
  le_lteq := ⟨fun _ => .inr rfl, fun _ => trivial⟩
  not_lt_zero _ h := h
  weak_case _ := .inr fun _ _ h => h.elim

-- @[rocq_alias unit_sidx_trivial]
instance unitSIdxZero : SIdxTrivial Unit := ⟨fun _ => rfl⟩

end Iris
