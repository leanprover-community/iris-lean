/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fernando Leal
-/
module

public import Iris.ProofMode
public import Iris.ProgramLogic.WeakestPre

public section

local stepindex Nat

namespace Iris.ProgramLogic

open Language Language.Notation BI

variable {hlc : outParam HasLC} {Expr State Obs Val}
variable [Λ : Language Expr State Obs Val]
variable {GF : BundledGFunctors}
variable [ι : IrisGS_gen hlc Expr GF]
variable {s : Stuckness} {E E₁ E₂ : CoPset} {v : Val} {e e₁ e₂ : Expr}
variable {σ : State} {P Q : IProp GF} {Φ : Val → IProp GF}

@[rocq_alias wp_lift_step_fupdN]
theorem wp_lift_step_fupdN (h : toVal e₁ = none) :
    (∀ σ₁ ns (obs : List Obs) nt,
      stateInterp σ₁ ns obs nt ={E,∅}=∗
      ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
      ∀ e₂ σ₂ eₜ ob obs',
        ⌜obs = ob ++ obs'⌝ -∗
        ⌜(e₁, σ₁) -<ob>-> (e₂,σ₂, eₜ)⌝ -∗
        £ (ι.numLatersPerStep ns + 1) ={∅}▷=∗^[ι.numLatersPerStep ns + 1] |={∅,E}=>
        stateInterp σ₂ (ns + 1) obs' (nt + eₜ.length) ∗
        WP e₂ @ s; E {{ Φ }} ∗
        [∗list] ef ∈ eₜ, WP ef @ s; ⊤ {{ ι.forkPost }})
    ⊢ WP e₁ @ s; E {{ Φ }} := by simp [(wp_unfold (e := e₁)).to_eq, wp.pre, h]

@[rocq_alias wp_lift_step_fupd]
theorem wp_lift_step_fupd (h : toVal e₁ = none) :
    (∀ σ₁ ns (obs : List Obs) nt,
      stateInterp σ₁ ns obs nt ={E,∅}=∗
      ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
      ∀ e₂ σ₂ eₜ ob obs',
        ⌜obs = ob ++ obs'⌝ -∗
        ⌜(e₁, σ₁) -<ob>-> (e₂,σ₂, eₜ)⌝ -∗
        £ 1 ={∅}=∗ ▷ |={∅,E}=>
        stateInterp σ₂ (ns + 1) obs' (nt + eₜ.length ) ∗
        WP e₂ @ s; E {{ Φ }} ∗
        [∗list] ef ∈ eₜ, WP ef @ s; ⊤ {{ ι.forkPost }})
    ⊢ WP e₁ @ s; E {{ Φ }} := by
  refine .trans ?_ <| wp_lift_step_fupdN h
  iintro Hwp %σ₁ %ns %obs %nt Hσ
  imod Hwp $$ Hσ with ⟨$, Hwp⟩
  iintro !> %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Hstep Hcred
  ihave Hcred := lc_weaken 1 (Nat.le_add_left 1 (ι.numLatersPerStep ns)) $$ Hcred
  refine .trans ?_ <| step_fupd_mono <|
    (laterN_intro _).trans <| step_fupdN_intro Std.LawfulSet.empty_subset
  iintro ⟨Hwp, Hcred⟩
  imod Hwp $$ [//] %Hstep Hcred with Hwp
  iapply step_fupd_intro Std.LawfulSet.empty_subset
  iassumption

@[rocq_alias wp_lift_stuck]
theorem wp_lift_stuck (h : toVal e = none) :
    (∀ σ ns obs nt, stateInterp σ ns obs nt ={E,∅}=∗ ⌜PrimStep.Stuck (e,σ)⌝)
    ⊢ WP e @ E ? {{ Φ }} := by
  iintro H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, h]
  iintro %σ₁ %ns %obs %nt Hσ
  imod H $$ Hσ with %Hirr
  replace ⟨_, Hirr⟩ := Hirr
  imodintro
  isplit
  · ipureintro; simp [Stuckness.MaybeReducible]
  iintro %e₂ %σ₂ %eₜ %_ %_ %_ %Hstep
  nomatch Hirr _ e₂ σ₂ eₜ Hstep

/-! ## Derived lifting lemmas -/

@[rocq_alias wp_lift_step]
theorem wp_lift_step (h : toVal e₁ = none) :
    (∀ σ₁ ns obs nt, stateInterp σ₁ ns obs nt ={E,∅}=∗
      ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
      ▷ ∀ e₂ σ₂ eₜ ob obs',
        ⌜obs = ob ++ obs'⌝ -∗
        ⌜(e₁, σ₁) -<ob>-> (e₂, σ₂, eₜ)⌝ -∗
        £ 1 ={∅,E}=∗
        stateInterp σ₂ (ns + 1) obs' (nt + eₜ.length) ∗
        WP e₂ @ s; E {{ Φ }} ∗
        [∗list] ef ∈ eₜ, WP ef @ s; ⊤ {{ ι.forkPost }})
    ⊢ WP e₁ @ s; E {{ Φ }} := by
  iintro H
  iapply wp_lift_step_fupd h
  iintro %σ₁ %ns %obs %nt Hσ
  imod H $$ %_ %_ %_ %_ Hσ with ⟨$, H⟩
  iintro !> %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Hstep Hcred !> !>
  iapply H $$ [//] %Hstep Hcred

@[rocq_alias wp_lift_pure_step_no_fork]
theorem wp_lift_pure_step_no_fork [Inhabited State] (E₂ : CoPset) :
    (∀ σ₁, match s with | .NotStuck => PrimStep.Reducible (e₁,σ₁) | _ => toVal e₁ = none) →
    (∀ obs σ₁ e₂ σ₂ eₜ, (e₁, σ₁) -<obs>-> (e₂, σ₂, eₜ) → obs = [] ∧ σ₂ = σ₁ ∧ eₜ = []) →
    (|={E₁}[E₂]▷=> ∀ obs e₂ eₜ σ, ⌜(e₁, σ) -<obs>-> (e₂, σ, eₜ)⌝ -∗ £ 1 -∗ WP e₂ @ s; E₁ {{ Φ }})
    ⊢ WP e₁ @ s; E₁ {{ Φ }} := by
  iintro %Hsafe %Hpure H
  have Hnone : toVal e₁ = none := by grind [Hsafe default]
  iapply wp_lift_step Hnone
  iintro %σ₁ %ns %obs %nt Hσ
  imod H
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro; cases s <;> grind -- TODO: Why is `grind [cases S]` not enough?
  inext
  iintro %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Hstep Hcred
  obtain ⟨rfl, rfl, rfl⟩ := Hpure _ _ _ _ _ Hstep
  dsimp only [List.nil_append, List.length_nil]
  obtain rfl : obs = obs' := by simpa using Hsplit
  imod ι.stateInterp_mono $$ Hσ with $
  imod Hclose
  imod H
  imodintro
  simp only [Algebra.BigOpL.bigOpL_nil]
  ispecialize H $$ [//] Hcred
  iframe

@[rocq_alias wp_lift_pure_stuck]
theorem wp_lift_pure_stuck [Inhabited State] :
    (∀ σ, PrimStep.Stuck (e,σ)) →
    True ⊢ WP e @ E ?{{ Φ }} := by
  iintro %Hstuck -
  have ⟨toVal_e, _⟩ := Hstuck default
  iapply wp_lift_stuck toVal_e
  iintro %σ %ns %obs' %nt -
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro -
  ipureintro
  apply Hstuck

@[rocq_alias wp_lift_atomic_step_fupd]
theorem wp_lift_atomic_step_fupd (h : toVal e₁ = none) (E₂ : CoPset) :
    (∀ σ₁ ns obs nt, stateInterp σ₁ ns obs nt ={E₁}=∗
      ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
      ∀ e₂ σ₂ eₜ ob obs',
        ⌜obs = ob ++ obs'⌝ -∗
        ⌜(e₁, σ₁) -<ob>-> (e₂, σ₂, eₜ)⌝ -∗
        £ 1 ={E₁}[E₂]▷=∗
        stateInterp σ₂ (ns + 1) obs' (nt + eₜ.length) ∗
        (∃ v, ⌜(toVal e₂) = some v⌝ ∧ Φ v) ∗
        [∗list] ef ∈ eₜ, WP ef @ s; ⊤ {{ ι.forkPost }})
    ⊢ WP e₁ @ s; E₁ {{ Φ }} := by
  iintro H
  iapply wp_lift_step_fupd h
  iintro %σ₁ %ns %obs %nt Hσ₁
  imod H $$ Hσ₁ with ⟨$, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Hstep Hcred
  imod Hclose with -
  imod H $$ [//] %Hstep Hcred with H
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose !>
  imod Hclose with -
  imod H with ⟨$, ⟨%v, %h, HQ⟩, $⟩
  iapply wp_value ⟨ToVal.coe_of_toVal_eq_some h⟩ $$ HQ

@[rocq_alias wp_lift_atomic_step]
theorem wp_lift_atomic_step (h : toVal e₁ = none) :
    (∀ σ₁ ns obs nt, stateInterp σ₁ ns obs nt ={E}=∗
      ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
      ▷ ∀ e₂ σ₂ eₜ ob obs',
        ⌜obs = ob ++ obs'⌝ -∗
        ⌜(e₁, σ₁) -<ob>-> (e₂, σ₂, eₜ)⌝ -∗
        £ 1 ={E}=∗
        stateInterp σ₂ (ns + 1) obs' (nt + eₜ.length ) ∗
        (∃ v, ⌜(toVal e₂) = some v⌝ ∧ Φ v) ∗
        [∗list] ef ∈ eₜ, WP ef @ s; ⊤ {{ ι.forkPost }})
    ⊢ WP e₁ @ s; E {{ Φ }} := by
  iintro H
  iapply wp_lift_atomic_step_fupd (E₂ := E) h
  iintro %σ₁ %ns %obs %nt Hσ₁
  imod H $$ [$] with ⟨$, H⟩
  iintro !> %e₂ %σ₂ %eₜ %_ %_ %Hsplit %Hstep Hcred !> !>
  iapply H $$ [//] %Hstep Hcred

@[rocq_alias wp_lift_pure_det_step_no_fork]
theorem wp_lift_pure_det_step_no_fork [Inhabited State] (E₂ : CoPset)
    (Hsafe : ∀ σ₁, match s with | .NotStuck => PrimStep.Reducible (e₁, σ₁) | _ => toVal e₁ = none)
    (Hpuredet : ∀ {σ₁ obs e₂' σ₂ eₜ'}, (e₁, σ₁) -<obs>-> (e₂', σ₂, eₜ') →
      obs = [] ∧ σ₂ = σ₁ ∧ e₂' = e₂ ∧ eₜ' = []) :
    (|={E}[E₂]▷=> £ 1 -∗ WP e₂ @ s; E {{ Φ }}) ⊢ WP e₁ @ s; E {{ Φ }} := by
  iintro H
  iapply wp_lift_pure_step_no_fork E₂ Hsafe (by grind only)
  iapply step_fupd_wand $$ H
  iintro H
  iintro %obs %e' %eₜ' %σ %aux
  obtain ⟨rfl, _, rfl, rfl⟩ := Hpuredet aux
  iassumption

@[rocq_alias wp_pure_step_fupd]
theorem wp_pure_step_fupd [Inhabited State] (E₂ : CoPset)
    [Hexec : PureExec φ n e₁ e₂] (Hφ : φ) :
    (|={E}[E₂]▷=>^[n] £ n -∗ WP e₂ @ s; E {{ Φ }}) ⊢ WP e₁ @ s; E {{ Φ }} := by
  replace Hexec := Hexec.pureExec Hφ
  iinduction Hexec using Relation.Iterate.head_induction_on with simp only [step_fupdN]
  | rfl =>
    iintro Hwp
    rw (occs := [2]) [fupd_wp_iff.to_eq]
    icases lc_zero with >Hz
    iapply Hwp $$ Hz
  | @head n e₁ e₃ _ _ IH =>
    iintro Hwp
    obtain ⟨Hsafe, Hdet⟩ := ‹e₁ -ᵖ-> e₃›
    iapply wp_lift_pure_det_step_no_fork E₂ (e₂ := e₃) ?Hred (by grind)
    case Hred =>
      intro σ
      have _ : PrimStep.Reducible (e₁, σ) := by grind only [reducible_of_reducibleNoObs]
      grind [cases Stuckness]
    iapply step_fupd_wand $$ Hwp
    iintro Hwp Hone
    iapply IH
    iapply step_fupdN_wand $$ Hwp
    iintro Hwp Hc
    iapply Hwp $$ [Hone Hc]
    iapply lc_split
    iframe

@[rocq_alias wp_pure_step_later]
theorem wp_pure_step_later [Inhabited State] [Hexec : PureExec φ n e₁ e₂] (Hφ : φ) :
    ▷^[n] (£ n -∗ WP e₂ @ s; E {{ Φ }}) ⊢ WP e₁ @ s; E {{ Φ }} := by
  refine .trans ?_  (wp_pure_step_fupd E Hφ)
  suffices Hwp : ∀ (P : IProp GF), ▷^[n] P ⊢ |={E}▷=>^[n] P by iapply Hwp
  intro P
  clear Hexec
  induction n with
  | zero => exact .rfl
  | succ n IH =>
    simp only [step_fupdN]
    rw [(laterN_succ_left n).to_eq]
    refine (later_mono IH).trans ?_
    exact step_fupd_intro Std.LawfulSet.subset_refl

end ProgramLogic

end Iris
