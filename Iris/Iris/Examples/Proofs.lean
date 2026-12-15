/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
-/
module

public import Iris.BI
public import Iris.ProofMode

@[expose] public section

namespace Iris.Examples
open Iris.BI

variable {SI : Type _} [SIdx SI]
local stepindex SI

theorem proof_example_1 [BI PROP] [BIPersistentlyExist PROP]
    (P Q R : PROP) (Φ : α → PROP) :
    P ∗ Q ∗ □ R ⊢ □ (R -∗ ∃ x, Φ x) -∗ ∃ x, Φ x ∗ P ∗ Q := by
  iintro ⟨HP, HQ, #HR⟩ #HRΦ
  ihave HΦ := HRΦ $$ HR
  icases HΦ with ⟨%x, _HΦ⟩
  iexists x
  isplitr
  · iassumption
  isplitl [HP]
  · iframe
  · iexact HQ

end Iris.Examples
