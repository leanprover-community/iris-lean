/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergei Stepanenko
-/
module

public import IrisMath.Transfinite

@[expose] public section

local stepindex Ordinal

namespace IrisMathTest
open Iris Iris.BI Iris.Examples.Transfinite

section BI

variable {PROP : Type _} [BI PROP]

example (P : PROP) (Φ : α → PROP) (a : α) : P ∗ □ (P -∗ Φ a) ⊢ ∃ x, Φ x := by
  iintro ⟨HP, #HΦ⟩
  iexists a
  iapply HΦ $$ HP

example (P Q : PROP) : ▷ P ∗ ▷ Q ⊢ ▷ (Q ∗ P) := by
  iintro ⟨HP, HQ⟩
  inext
  iframe

example [BILoeb PROP] (P : PROP) : □ (▷ P -∗ P) ⊢ P := by
  iintro #H
  iloeb as IH
  iapply H $$ IH

example (φ : Prop) (P : PROP) : ▷ ⌜φ⌝ ∗ P ⊢ ◇ (⌜φ⌝ ∗ P) := by
  iintro ⟨>%hφ, HP⟩
  imodintro
  iframe
  ipureintro
  exact hφ

end BI

section Sbi

variable {PROP : Type _} [Sbi PROP] [SbiEmpValidExist PROP]

example (Φ : Nat → PROP) (h : ⊢ ∃ n, Φ n) : ∃ n, ⊢ Φ n :=
  exists_soundness h

end Sbi

end IrisMathTest
