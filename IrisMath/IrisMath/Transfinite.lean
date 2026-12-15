/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergei Stepanenko
-/
module

public import Mathlib.SetTheory.Ordinal.Family
public import IrisMath.StepIndex

@[expose] public section

namespace Iris.Examples.Transfinite
open Iris.BI

theorem exists_soundness.{u} {PROP : Type _} [Sbi (SI := Ordinal.{u}) PROP] [SbiEmpValidExist PROP]
    {A : Type _} [Small.{u} A] {Φ : A → PROP} (h : ⊢ ∃ x, Φ x) : ∃ x, ⊢ Φ x :=
  exists_soundness_of_bounded (fun f => ⟨⨆ x, f x, Ordinal.le_iSup f⟩) h

end Iris.Examples.Transfinite
