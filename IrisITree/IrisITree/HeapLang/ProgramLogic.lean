/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunsong Yang, Michael Sammler
-/

module

public import IrisITree.Core.Wpi
public import IrisITree.Effects
public import IrisITree.HeapLang.Semantics
public import Iris.BI.WeakestPre
public import Iris.Instances.IProp
public import Iris.Instances.Lib.FUpd

@[expose] public section
namespace IrisITree

open Iris Iris.HeapLang ITree ITree.Effects

class heaplangHGpreS (GF : BundledGFunctors) where
  heaplangH_heapHG : heapHGpreS GF Loc Val

attribute [reducible, instance] heaplangHGpreS.heaplangH_heapHG

class heaplangHGS (GF : BundledGFunctors) where
  heaplangH_heapHGS : heapHGS GF Loc Val

attribute [reducible, instance] heaplangHGS.heaplangH_heapHGS

section handler

variable {GF} [InvGS GF] [heaplangHGS GF]
variable {m : IProp GF → IProp GF} [StepMod m]

/-- HeapLang's logical handler: one handler per effect in `heaplangE`. -/
abbrev heaplangH (m : IProp GF → IProp GF) [StepMod m] : IHandler (IProp GF) heaplangE :=
  concH ⊕ₕ heapH ⊕ₕ failH ⊕ₕ demonicH Loc ⊕ₕ stepH m

/-- The explicit step-mode interface for rules shared by partial and total WP. -/
instance wp_heaplang_stepMode : Wp (IProp GF) Exp Val (StepMode (IProp GF)) where
  wp stepm M e Φ :=
    WPi e.denote @> (heaplangH stepm.m); M {{ Φ }}

section proofmode_instances

open ProofMode

variable {stepm : StepMode (IProp GF)}

instance elimAcc_wp (e : Exp) (Φ : Val → IProp GF) {X} (Ms M : CoPset) (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) :
    ElimAcc True (fupd Ms M) (fupd M Ms) α β γ (WP e @ stepm; Ms {{ Φ }})
      (fun x => WP e @ stepm; M {{ v, |={M}=> β x ∗ (γ x -∗? |={Ms}=> Φ v) }}) :=
  elimAcc_wpi (H := @heaplangH _ _ _ stepm.m stepm.step_mod) e.denote Φ M α β γ

instance isExcept0_wp (e : Exp) (Φ : Val → IProp GF) (M : CoPset) :
    IsExcept0 (WP e @ stepm; M {{ Φ }}) :=
  isExcept0_wpi (H := heaplangH stepm.m) (Ms := M) (Me := M) e.denote Φ

end proofmode_instances

end handler

section wpi_rules

variable {GF} [InvGS GF] [heaplangHGS GF] {m : IProp GF → IProp GF} [StepMod m]

theorem wpi_step_pure E (v : Val) (Φ : Val → IProp GF) :
    m (Φ v) -∗
    WPi (do step; pure v) @> heaplangH m; E {{ Φ }} := by
  iintro HΦ
  wpi_apply wpi_step
  iapply StepMod.map $$ HΦ
  iintro HΦ !>
  wpi_apply wpi_pure $$ HΦ

theorem wpi_yieldIfNotVal (e : Exp) (Φ : Unit → IProp GF) :
    Φ () -∗
    WPi e.yieldIfNotVal @> heaplangH m; ⊤ {{ Φ }} := by
  cases e <;> simp only [Exp.yieldIfNotVal]
  · iintro HΦ; wpi_apply wpi_pure $$ [$]
  all_goals
    iintro HΦ; wpi_apply wpi_yield $$ [$]

theorem wpi_cont (e : Exp) (Φ : Val → IProp GF) :
    m (WP e @ step[m]; ⊤ {{ Φ }}) -∗
    WPi (do step; e.yieldIfNotVal; e.denote) @> heaplangH m; ⊤ {{ Φ }} := by
  iintro Hwp
  wpi_apply wpi_step
  iapply StepMod.map $$ Hwp
  iintro Hwp !>
  wpi_apply wpi_yieldIfNotVal
  iframe

theorem wpi_denoteYield (e : Exp) (Φ : Val → IProp GF) :
    WPi e.denote @> heaplangH m; ⊤ {{ Φ }} -∗
    WPi (if e.isVal then e.denote else yieldAfter e.denote) @> heaplangH m; ⊤ {{ Φ }} := by
  split
  · iintro $
  · rw [ConcE.yieldAfter]
    iintro Hwp
    wpi_apply wpi_wand $$ Hwp
    iintro %v HΦ
    wpi_apply wpi_yield
    iapply HΦ

end wpi_rules

section wp_rules

variable {GF} [InvGS GF] [G : heaplangHGS GF] {m : IProp GF → IProp GF}
local bi (IProp GF)

theorem wp_unfold {stepm : StepMode (IProp GF)} {M : CoPset} (e : Exp) (Φ : Val → IProp GF) :
    WP e @ stepm; M {{ Φ }} = WPi e.denote @> heaplangH stepm.m; M {{ Φ }} := rfl

/-- The identity (total) WP implies the later (partial) WP. -/
theorem wp_later_weaken {M : CoPset} (e : Exp) (Φ : Val → IProp GF) :
    WP e @ step[id]; M {{ Φ }} -∗
    WP e @ step[BI.later]; M {{ Φ }} := by
  simp only [wp_unfold]
  iintro Hwp
  wpi_apply wpi_wandH $$ Hwp

variable [StepMod m]

/-- Evaluate an expression in an evaluation context. The full mask accounts for yields. -/
theorem wp_bind (K : List ECtxItem) (e : Exp) (Φ : Val → IProp GF) :
    WP e @ step[m]; ⊤ {{ v, WP (ProgramLogic.fill K hl(v(&v))) @ step[m]; ⊤ {{ Φ }} }} -∗
    WP (ProgramLogic.fill K e) @ step[m]; ⊤ {{ Φ }} := by
  iintro Hwp
  cases K with
  | nil =>
    simp only [ProgramLogic.EctxItemLanguage.fill_nil, wp_unfold, ← val_to_ofVal, Exp.denote.eq_1]
    wpi_apply wpi_fupd
    wpi_apply wpi_wand $$ Hwp
    iintro %v Hval
    wpi_apply wpi_pure_fupd Φ v $$ Hval
  | cons Ki K =>
    simp only [wp_unfold]
    rw [denote_bind _ _ (List.cons_ne_nil _ _)]
    rw [Exp.denoteYield]
    wpi_apply wpi_denoteYield $$ Hwp

theorem wp_wand {M : CoPset} (e : Exp) (Φ Ψ : Val → IProp GF) :
    WP e @ step[m]; M {{ Φ }} -∗
    (∀ v, Φ v -∗ Ψ v) -∗
    WP e @ step[m]; M {{ Ψ }} :=
  wpi_wand _ _

theorem wp_frame_l {M : CoPset} (e : Exp) P (Φ : Val → IProp GF) :
    P ∗ WP e @ step[m]; M {{ Φ }} -∗
    WP e @ step[m]; M {{v , P ∗ Φ v}} := by
  iintro ⟨HP, Hwp⟩
  wpi_apply wp_wand $$ Hwp [HP]
  iintro %_ _
  iframe

theorem wp_atomic E1 E2 (e : Exp) (Φ : Val → IProp GF) :
    (|={E1,E2}=> WP e @ step[m]; E2 {{ v, |={E2,E1}=> Φ v }}) -∗
    WP e @ step[m]; E1 {{ Φ }} := by
  simp only [wp_unfold]
  iintro > >Hwp
  wpi_apply wpi_fupd_empty
  ihave Hwp := wpi_fupd_empty $$ Hwp
  wpi_apply wpi_wand $$ Hwp
  iintro %_ > > $

theorem fupd_wp {M : CoPset} (e : Exp) (Φ : Val → IProp GF) :
    (|={M}=> WP e @ step[m]; M {{ v, Φ v }}) -∗
    WP e @ step[m]; M {{ Φ }} := by
  wpi_apply (fupd_wpi _).mpr

theorem wp_fupd {M : CoPset} (e : Exp) (Φ : Val → IProp GF) :
    WP e @ step[m]; M {{ v, |={M}=> Φ v }} -∗
    WP e @ step[m]; M {{ Φ }} := by
  wpi_apply (wpi_fupd _).mpr

theorem wp_val {M : CoPset} (v : Val) (Φ : Val → IProp GF) :
    Φ v -∗
    WP hl(v(&v)) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold]
  rw [← val_to_ofVal, Exp.denote.eq_1]
  wpi_apply wpi_pure $$ [$]

theorem wp_unop {M : CoPset} (op : UnOp) (v v' : Val) (Φ : Val → IProp GF) :
    op.denote v = pure v' →
    m (Φ v') -∗
    WP (Exp.unop op hl_val(&v)) @ step[m]; M {{ Φ }} := by
  iintro %Hop HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_5, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, LawfulMonad.pure_bind]
  rw [Hop]
  simp only [LawfulMonad.pure_bind]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_binop {M : CoPset} (op : BinOp) (v₁ v₂ v' : Val) (Φ : Val → IProp GF) :
    op.denote v₁ v₂ = pure v' →
    m (Φ v') -∗
    WP (Exp.binop op hl_val(&v₁) hl_val(&v₂)) @ step[m]; M {{ Φ }} := by
  iintro % Hop HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_6, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, LawfulMonad.pure_bind]
  rw [Hop]
  simp only [LawfulMonad.pure_bind]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_if_true (e₁ e₂ : Exp) (Φ : Val → IProp GF) :
    m (WP e₁ @ step[m]; ⊤ {{ Φ }}) -∗
    WP hl(if #true then &e₁ else &e₂) @ step[m]; ⊤ {{ Φ }} := by
  iintro Hwp
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_7, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.bool!]
  wpi_pures
  simp only [↓reduceIte]
  wpi_apply wpi_cont $$ [$]

theorem wp_if_false (e₁ e₂ : Exp) (Φ : Val → IProp GF) :
    m (WP e₂ @ step[m]; ⊤ {{ Φ }}) -∗
    WP hl(if #false then &e₁ else &e₂) @ step[m]; ⊤ {{ Φ }} := by
  iintro Hwp
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_7, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.bool!]
  wpi_pures
  simp only [Bool.false_eq_true, ↓reduceIte]
  wpi_apply wpi_cont $$ [$]

theorem wp_app (f x : Binder) (v : Val) (e : Exp) (Φ : Val → IProp GF) :
    m (WP ((e.subst f hl_val(rec &f &x := &e)).subst x v) @ step[m]; ⊤ {{ Φ }}) -∗
    WP hl(v(rec &f &x := &e) &v) @ step[m]; ⊤ {{ Φ }} := by
  iintro Hwp
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_4, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, LawfulMonad.pure_bind, Val.rec!]
  wpi_apply wpi_cont $$ [$]

theorem wp_rec {M : CoPset} (f x : Binder) (e : Exp) (Φ : Val → IProp GF) :
    m (Φ hl_val(rec &f &x := &e)) -∗
    WP hl(rec &f &x := &e) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold, Exp.denote.eq_3]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_pair {M : CoPset} (v₁ v₂ : Val) (Φ : Val → IProp GF) :
    m (Φ hl_val((&v₁, &v₂))) -∗
    WP hl((&v₁, &v₂)) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_8, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, LawfulMonad.pure_bind]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_fst {M : CoPset} (v₁ v₂ : Val) (Φ : Val → IProp GF) :
    m (Φ v₁) -∗
    WP hl(fst(v((&v₁, &v₂)))) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_9, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.pair!]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_snd {M : CoPset} (v₁ v₂ : Val) (Φ : Val → IProp GF) :
    m (Φ v₂) -∗
    WP hl(snd(v((&v₁, &v₂)))) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_10, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.pair!]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_injL {M : CoPset} (v : Val) (Φ : Val → IProp GF) :
    m (Φ hl_val(injl(&v))) -∗
    WP hl(injl(&v)) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_11, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_injR {M : CoPset} (v : Val) (Φ : Val → IProp GF) :
    m (Φ hl_val(injr(&v))) -∗
    WP hl(injr(&v)) @ step[m]; M {{ Φ }} := by
  iintro HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_12, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1]
  wpi_apply wpi_step_pure $$ [$]

theorem wp_caseL (v : Val) (e₁ e₂ : Exp) (Φ : Val → IProp GF) :
    m (WP hl(&e₁ &v) @ step[m]; ⊤ {{ Φ }}) -∗
    WP (Exp.case hl_val(injl(&v)) e₁ e₂) @ step[m]; ⊤ {{ Φ }} := by
  iintro Hwp
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_13, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1]
  wpi_apply wpi_cont $$ [$]

theorem wp_caseR (v : Val) (e₁ e₂ : Exp) (Φ : Val → IProp GF) :
    m (WP hl(&e₂ &v) @ step[m]; ⊤ {{ Φ }}) -∗
    WP (Exp.case hl_val(injr(&v)) e₁ e₂) @ step[m]; ⊤ {{ Φ }} := by
  iintro Hwp
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_13, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1]
  wpi_apply wpi_cont $$ [$]

theorem wp_fork (e : Exp) (Φ : Val → IProp GF) :
    m (Φ hl_val(#())) -∗
    WP e @ step[m]; ⊤ {{ v, ⌜v = hl_val(#())⌝ }} -∗
    WP hl(fork(&e)) @ step[m]; ⊤ {{ Φ }} := by
  iintro HΦ Hwp
  simp only [wp_unfold, Exp.denote.eq_21, Exp.denoteYield, Exp.isVal]
  wpi_apply wpi_fork $$ [HΦ]
  · wpi_apply wpi_step_pure $$ [$]
  · cases e <;> simp only [↓reduceIte, ConcE.yieldAfter, Bool.false_eq_true]
    · wpi_apply wpi_wand $$ Hwp
      iintro %_ _
      wpi_apply wpi_pure
      itrivial
    all_goals
      wpi_apply wpi_wand $$ Hwp
      iintro %_ _
      wpi_apply wpi_yield
      itrivial

section heap_rules

variable {M : CoPset}

theorem wp_allocN (n : Int) (v : Val) (Φ : Val → IProp GF) :
    0 < n →
    ↑heapH_inv_name ⊆ M →
    m iprop(∀ l : Loc,
      ([∗list] i ∈ List.range n.toNat, (l + Int.ofNat i) ↦ v) -∗
      Φ hl_val(#l)) -∗
    WP hl(allocn(#n, &v)) @ step[m]; M {{ Φ }} := by
  iintro %Hpos %Hmask HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_14, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.int!]
  wpi_pures
  simp only [Int.not_le.mpr Hpos, ↓reduceIte]
  wpi_apply wpi_allocN _ _ _ _ Hmask with %l Hpts
  wpi_apply wpi_step_pure
  iapply StepMod.map $$ HΦ
  iintro HΦ
  iapply HΦ $$ %l Hpts

theorem wp_alloc (v : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    m iprop(∀ l, l ↦ v -∗ Φ hl_val(#l)) -∗
    WP hl(ref(&v)) @ step[m]; M {{ Φ }} := by
  iintro %Hmask HΦ
  wpi_apply wp_allocN 1 _ _ (by omega) Hmask
  iapply StepMod.map $$ HΦ
  iintro HΦ %l Hpts
  iapply HΦ $$ %l
  simp only [Int.ofNat_eq_natCast, Int.toNat_one, List.range_one, Algebra.BigOpL.bigOpL_cons,
    Int.cast_ofNat_Int, LawfulLoc.add_zero, Algebra.BigOpL.bigOpL_nil]
  icases Hpts with ⟨$, -⟩

theorem wp_load (l : Loc) (v : Val) (dq : DFrac) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦{dq} v -∗
    m iprop(l ↦{dq} v -∗ Φ v) -∗
    WP hl(!#l) @ step[m]; M {{ Φ }} := by
  iintro %Hmask Hpt HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_16, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!]
  wpi_apply wpi_load! _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

theorem wp_store (l : Loc) (v v' : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦ v -∗
    m iprop(l ↦ v' -∗ Φ hl_val(#())) -∗
    WP hl(#l ← &v') @ step[m]; M {{ Φ }} := by
  iintro %Hmask Hpt HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_17, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!]
  wpi_apply wpi_store! _ _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

theorem wp_free (l : Loc) (v : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦ v -∗
    m iprop(l ↦? (none : Option Val) -∗ Φ hl_val(#())) -∗
    WP hl(free(#l)) @ step[m]; M {{ Φ }} := by
  iintro %Hmask Hpt HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_15, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!]
  wpi_apply wpi_storeOpt _ _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

theorem wp_xchg (l : Loc) (v v' : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦ v -∗
    m iprop(l ↦ v' -∗ Φ v) -∗
    WP hl(xchg(#l, &v')) @ step[m]; M {{ Φ }} := by
  iintro %Hmask Hpt HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_19, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!]
  wpi_apply wpi_store! _ _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

theorem wp_cmpXchg_fail (l : Loc) (dq : DFrac) (v' v₁ v₂ : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    v' ≠ v₁ →
    v'.compareSafe v₁ = true →
    l ↦{dq} v' -∗
    m iprop(l ↦{dq} v' -∗ Φ hl_val((&v', #false))) -∗
    WP hl(cmpXchg(#l, &v₁, &v₂)) @ step[m]; M {{ Φ }} := by
  iintro %Hmask %Hneq %Hcmp Hpt HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_18, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!]
  wpi_apply wpi_load! _ _ Hmask $$ Hpt with Hpt
  simp only [Hcmp, Hneq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

theorem wp_cmpXchg_suc (l : Loc) (v' v₁ v₂ : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    v' = v₁ →
    v'.compareSafe v₁ = true →
    l ↦ v' -∗
    m iprop(l ↦ v₂ -∗ Φ hl_val((&v', #true))) -∗
    WP hl(cmpXchg(#l, &v₁, &v₂)) @ step[m]; M {{ Φ }} := by
  iintro %Hmask %Heq %Hcmp Hpt HΦ; subst Heq
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_18, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!]
  wpi_apply wpi_load! _ _ Hmask $$ Hpt with Hpt
  simp only [Hcmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  wpi_apply wpi_store! _ _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

theorem wp_faa (l : Loc) (i₁ i₂ : Int) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦ hl_val(#i₁) -∗
    m iprop(l ↦ hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
    WP hl(faa(#l, #i₂)) @ step[m]; M {{ Φ }} := by
  iintro %Hmask Hpt HΦ
  simp only [wp_unfold, ← val_to_ofVal, Exp.denote.eq_20, Exp.denoteYield, Exp.isVal, ↓reduceIte,
    Exp.denote.eq_1, Val.loc!, Val.int!]
  wpi_apply wpi_load! _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_store! _ _ _ Hmask $$ Hpt with Hpt
  wpi_apply wpi_step_pure
  iapply StepMod.wand $$ HΦ Hpt

end heap_rules

end wp_rules

end IrisITree
