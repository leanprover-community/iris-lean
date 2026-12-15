/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunsong Yang, Michael Sammler
-/

module

import Iris.ProofMode
public import ITree.Effects.State
public import IrisITree.Core.Wpi

public section

local stepindex Nat

namespace IrisITree

open Iris Iris.BI ITree ITree.Effects

variable {PROP : Type _} [BI PROP] [BIFUpdate PROP]
  {S : Type _} (stateInterp : S → PROP)

def stateH : IHandler PROP (stateE S) where
  ihandle i Φ _ := iprop% ∀ s, stateInterp s ={∅}=∗ stateInterp (i s) ∗ Φ s
  ihandle_mono _ _ _ _ _ := by
    iintro HΦwand #Hswand HH %st Hst
    imod HH $$ Hst with ⟨$, HΦ⟩
    imodintro
    iapply HΦwand $$ HΦ

instance : Sequential (stateH stateInterp) := by
  constructor
  unfold stateH
  iintro %i %Φ %s $

section wpi_rules

variable {E : Effect} {H : IHandler PROP E}
  [stateE S -< E] [Hin : InH (stateH stateInterp) H]
  (Ms Me : CoPset)

theorem wpi_modify (f : S → S) (Φ : S → PROP) :
    (∀ s, stateInterp s ={Ms, Me}=∗ stateInterp (f s) ∗ Φ s) -∗
    WPi StateE.modify f @> H; Ms, Me {{ Φ }} := by
  iintro Hw
  unfold StateE.modify
  iapply wpi_trigger
  iapply fupd_mask_intro (by simp)
  iintro Hm
  unfold stateH
  iintro %s Hs
  imod Hm
  imod Hw $$ Hs with ⟨$, $⟩
  iapply fupd_mask_intro (by simp)
  iintro $

theorem wpi_stateE_get (Φ : S → PROP) :
    (∀ s, stateInterp s ={Ms, Me}=∗ stateInterp s ∗ Φ s) -∗
    WPi StateE.get @> H; Ms, Me {{Φ}} :=
  wpi_modify stateInterp Ms Me id Φ

theorem wpi_get (Φ : S → PROP) :
    (∀ s, stateInterp s ={Ms, Me}=∗ stateInterp s ∗ Φ s) -∗
    WPi get @> H; Ms, Me {{Φ}} := wpi_stateE_get _ _ _ _

theorem wpi_stateE_set s' (Φ : PUnit → PROP) :
    (∀ s, stateInterp s ={Ms, Me}=∗ stateInterp s' ∗ Φ ⟨⟩) -∗
    WPi StateE.set s' @> H; Ms, Me {{Φ}} := by
  iintro Hw
  unfold StateE.set
  iapply wpi_bind_strong Me
  iapply wpi_modify
  iintro %s Hs
  imod Hw $$ Hs with ⟨$, HΦ⟩
  imodintro
  iapply wpi_pure $$ HΦ

theorem wpi_set s' (Φ : PUnit → PROP) :
    (∀ s, stateInterp s ={Ms, Me}=∗ stateInterp s' ∗ Φ ⟨⟩) -∗
    WPi set s' @> H; Ms, Me {{Φ}} := wpi_stateE_set _ _ _ _ _

end wpi_rules

section exec

open ITree.Exec

instance stateEH_adequate : SEHandlerAdequate (stateH stateInterp) (stateEH S) where
  inv s := stateInterp s
  adequate Φ1 Φ2 Hhandle := by
    simp only [stateH, stateEH] at Hhandle ⊢
    iintro Hs Hinv
    imod Hs $$ [$] with ⟨Hstate, $⟩
    imodintro
    iframe %Hhandle Hstate

end exec

end IrisITree
