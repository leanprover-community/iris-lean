/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros
-/
module

public import Iris.HeapLang.PrimitiveLaws
public import Iris.ProgramLogic.TotalAdequacy

/-! # Total adequacy of HeapLang -/

@[expose] public section
namespace Iris.HeapLang

open ProgramLogic Language Iris.Std FromMathlib

/-- A total weakest precondition for `e` makes the thread pool `[e]` strongly normalizing. -/
@[rocq_alias heap_lang.heap_total]
theorem heap_total [HeapLangGpreS hlc GF] (s : Stuckness) (e : Exp) (σ : State)
    (φ : Val → Prop) (m : Nat)
    (Hwp : ∀ [HeapLangGS hlc GF], ⊢@{IProp GF} invHeapInv -∗ £ m -∗ WP e @ s ; ⊤ [{ v, ⌜φ v⌝ }]) :
    Relation.StronglyNormalizing ErasedStep ([e], σ) := by
  refine twp_total (hlc := hlc) (GF := GF) s e σ (fun v => iprop(⌜φ v⌝)) 0 m ?_
  iintro %_
  imod genHeap_init (GF := GF) (H := HeapF) σ.heap with ⟨%γh, Hh, -⟩
  imod invHeap_init Loc _ (GF := GF) (H := HeapF) (E := ⊤) with ⟨%γi, >Hi⟩
  imod ProphMap.init (H := ProphMapF) ([] : List Observation) σ.usedProphId with ⟨%Gproph, Hproph⟩
  imod MonoNat.own_alloc (GF := GF) 0 with ⟨%γs, Hsteps, -⟩
  letI : HeapLangGS hlc GF := ⟨γh, Gproph, γi, inferInstance, γs⟩
  imodintro
  iexists (fun σ ns κs nt => stateInterp (GF := GF) σ ns κs nt)
  iexists (fun n => n), (fun _ => iprop(True)),
    (heapLangInst (hlc := hlc) (GF := GF)).stateInterp_mono
  simp only [stateInterp, steps_auth]
  ihave Hwp := (@Hwp _) $$ Hi
  iframe

end Iris.HeapLang
