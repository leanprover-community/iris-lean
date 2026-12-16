/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.HeapLang.Syntax
public import Iris.HeapLang.Semantics
public import Iris.HeapLang.Notation
public import Iris.HeapLang.Instances
public import Iris.ProgramLogic.WeakestPre
public import Iris.ProgramLogic.TotalWeakestPre
public import Iris.ProgramLogic.Adequacy
public import Iris.ProgramLogic.TotalEctxLifting
public import Iris.ProgramLogic.Lifting
public import Iris.BI.Lib.GenHeap
public import Iris.BI.Lib.ProphMap
public import Iris.BI.Lib.InvHeap
public import Iris.Std.GenSetsInstances
public import Iris.ProofMode
public import Std.Data.ExtTreeMap

@[expose] public section

namespace Iris.HeapLang

open Iris ProgramLogic Language.Notation Iris.Std FromMathlib

section HeapLangGS

abbrev ProphMapF := fun V => Std.ExtTreeMap ProphId V compare

@[rocq_alias heap_lang.heapGpreS]
class HeapLangGpreS (hlc : outParam HasLC) (GF : BundledGFunctors) extends InvGpreS GF where
  heap_pre : genHeapPreS Loc (Option Val) GF HeapF
  proph_pre : prophMapPreS ProphId (Val × Val) GF ProphMapF
  inv_heap_pre : invHeapPreS Loc (Option Val) GF HeapF

attribute [reducible, instance] HeapLangGpreS.heap_pre
attribute [reducible, instance] HeapLangGpreS.proph_pre
attribute [reducible, instance] HeapLangGpreS.inv_heap_pre

#rocq_ignore heap_lang.«heapΣ» "Superseded by the `HeapLangGpreS` typeclass on `BundledGFunctors`."
#rocq_ignore heap_lang.subG_heapGpreS "Superseded by Lean's direct `ElemG` typeclass synthesis."

/-! ### The heap_lang points-to assertion
The HeapLang points-to assertion is `gen_heap`'s at `some v`. Freed locations
(`none`) have no HeapLang points-to. -/

section pointsTo

open ProofMode

variable {GF : BundledGFunctors} [genHeapGS Loc (Option Val) GF HeapF]
local bi (IProp GF)

@[rocq_alias heap_lang.pointsto]
def pointsTo (l : Loc) (dq : DFrac) (v : Val) : IProp GF := Iris.pointsTo l dq (some v)

scoped notation:50 (priority := high) l:50 " ↦{" dq "} " v:50 => HeapLang.pointsTo l dq v
scoped notation:50 (priority := high) l:50 " ↦ " v:50 => HeapLang.pointsTo l (DFrac.own 1) v

variable {l l₁ l₂ : Loc} {dq dq₁ dq₂ : DFrac} {v v₁ v₂ : Val} {q : Qp}

@[rocq_alias heap_lang.pointsto_timeless]
instance instTimelessPointsTo : BI.Timeless (l ↦{dq} v) :=
  inferInstanceAs (BI.Timeless (Iris.pointsTo l dq (some v)))

@[rocq_alias heap_lang.pointsto_fractional]
instance instFractionalPointsTo : Fractional (l ↦{.own ·} v) :=
  inferInstanceAs (Fractional fun q => Iris.pointsTo l (.own q) (some v))

@[rocq_alias heap_lang.pointsto_as_fractional]
instance instAsFractionalPointsTo : AsFractional (l ↦{.own q} v) ioΦ (l ↦{.own ·} v) ioq q :=
  inferInstanceAs
    (AsFractional (Iris.pointsTo l (.own q) (some v)) ioΦ (fun q => Iris.pointsTo l (.own q) (some v)) ioq q)

@[rocq_alias heap_lang.pointsto_persistent]
instance instPersistentPointsTo : BI.Persistent (l ↦{.discard} v) :=
  inferInstanceAs (BI.Persistent (Iris.pointsTo l .discard (some v)))

@[rocq_alias heap_lang.pointsto_combine_sep_gives]
instance instCombineSepGivesPointsTo :
    CombineSepGives (l ↦{dq₁} v₁) (l ↦{dq₂} v₂) iprop(⌜✓ (dq₁ • dq₂) ∧ v₁ = v₂⌝) where
  combine_sep_gives := by
    unfold pointsTo
    iintro H
    icases pointsTo_op_cmraValid $$ H with ⟨%Hv, %Heq⟩
    imodintro
    ipureintro
    exact ⟨Hv, Option.some.inj Heq⟩

@[rocq_alias heap_lang.primitive_laws.pointsto_combine]
theorem pointsTo_combine : l ↦{dq₁} v₁ ∗ l ↦{dq₂} v₂ ⊢ l ↦{dq₁ • dq₂} v₁ ∗ ⌜v₁ = v₂⌝ := by
  unfold pointsTo
  iintro H
  icases Iris.pointsTo_combine $$ H with ⟨H, %Heq⟩
  iframe H
  ipureintro
  exact Option.some.inj Heq

/-- Lower priority than `combineSepAsFractional`, which kicks in for `DFrac.own`. -/
@[rocq_alias heap_lang.pointsto_combine_as]
instance (priority := default - 15) instCombineSepAsPointsTo :
    CombineSepAs (l ↦{dq₁} v₁) (l ↦{dq₂} v₂) (l ↦{dq₁ • dq₂} v₁) where
  combine_sep_as := by
    iintro H
    icases pointsTo_combine $$ H with ⟨$, -⟩

@[rocq_alias heap_lang.pointsto_valid]
theorem pointsTo_cmraValid : l ↦{dq} v ⊢ ⌜✓ dq⌝ := Iris.pointsTo_cmraValid

@[rocq_alias heap_lang.pointsto_valid_2]
theorem pointsTo_op_cmraValid : l ↦{dq₁} v₁ ∗ l ↦{dq₂} v₂ ⊢ ⌜✓ (dq₁ • dq₂)⌝ ∧ ⌜v₁ = v₂⌝ := by
  unfold pointsTo
  iintro H
  icases Iris.pointsTo_op_cmraValid $$ H with ⟨%Hv, %Heq⟩
  isplit <;> ipureintro
  · exact Hv
  · exact Option.some.inj Heq

@[rocq_alias heap_lang.primitive_laws.pointsto_agree]
theorem pointsTo_agree : l ↦{dq₁} v₁ ∗ l ↦{dq₂} v₂ ⊢ ⌜v₁ = v₂⌝ := by
  unfold pointsTo
  iintro H
  icases Iris.pointsTo_agree $$ H with %Heq
  ipureintro; exact Option.some.inj Heq

@[rocq_alias heap_lang.pointsto_frac_ne]
theorem pointsTo_frac_ne (Hk : ¬ ✓ (dq₁ • dq₂)) :
    ⊢ l₁ ↦{dq₁} v₁ -∗ l₂ ↦{dq₂} v₂ -∗ ⌜l₁ ≠ l₂⌝ :=
  Iris.pointsTo_frac_ne Hk

@[rocq_alias heap_lang.pointsto_ne]
theorem pointsTo_ne : ⊢ l₁ ↦ v₁ -∗ l₂ ↦{dq₂} v₂ -∗ ⌜l₁ ≠ l₂⌝ := Iris.pointsTo_ne

@[rocq_alias heap_lang.pointsto_persist]
theorem pointsTo_persist : ⊢ l ↦{dq} v ==∗ l ↦{.discard} v := Iris.pointsTo_persist

@[rocq_alias heap_lang.pointsto_unpersist]
theorem pointsTo_unpersist : ⊢ l ↦{.discard} v ==∗ ∃ q, l ↦{.own q} v := Iris.pointsTo_unpersist

@[rocq_alias heap_lang.frame_pointsto]
instance (priority := high) instFramePointsTo (p : Bool) (q₁ q₂ r : Qp)
    [FrameFractionalQp q₁ q₂ r] :
    Frame p (l ↦{.own q₁} v) (l ↦{.own q₂} v) (l ↦{.own r} v) :=
  frame_fractional (l ↦{.own ·} v) q₁ q₂ r

end pointsTo

/-! ### The heap_lang invariant points-to assertions
The `gen_inv_heap` assertions at `some v`, with a predicate on `Val` that rules out
freed locations. -/

section invPointsTo

variable {GF : BundledGFunctors} [InvGS_gen hlc GF] [genHeapGS Loc (Option Val) GF HeapF]
  [invHeapGS Loc (Option Val) GF HeapF]
local bi (IProp GF)

@[rocq_alias heap_lang.inv_pointsto_own]
def invPointsToOwn (l : Loc) (v : Val) (I : Val → Prop) : IProp GF :=
  Iris.invPointsToOwn l (some v) (·.elim False I)

@[rocq_alias heap_lang.inv_pointsto]
def invPointsTo (l : Loc) (I : Val → Prop) : IProp GF :=
  Iris.invPointsTo l (·.elim False I)

scoped notation:50 (priority := high) l:50 " ↦_" I:max v:50 => HeapLang.invPointsToOwn l v I
scoped notation:50 (priority := high) l:50 " ↦_" I:max "□" => HeapLang.invPointsTo l I

#rocq_ignore heap_lang.inv_pointsto_own_proper
  "Pointwise `Iff` on `Val → Prop` is Lean equality by `funext`/`propext`; congruence is `congrArg`."
#rocq_ignore heap_lang.inv_pointsto_proper
  "Pointwise `Iff` on `Val → Prop` is Lean equality by `funext`/`propext`; congruence is `congrArg`."

variable {E : CoPset} {l : Loc} {v : Val} {I : Val → Prop}

@[rocq_alias heap_lang.make_inv_pointsto]
theorem make_invPointsTo (hN : ↑invHeapN ⊆ E) (hI : I v) :
    invHeapInv -∗ l ↦ v ={E}=∗ l ↦_I v :=
  Iris.make_invPointsTo (v := some v) (I := (·.elim False I)) hN hI

omit [genHeapGS Loc (Option Val) GF HeapF] in
@[rocq_alias heap_lang.inv_pointsto_own_inv]
theorem invPointsToOwn_inv : l ↦_I v -∗ l ↦_I □ := Iris.invPointsToOwn_inv _ _ _

@[rocq_alias heap_lang.inv_pointsto_own_acc_strong]
theorem invPointsToOwn_acc_strong (hN : ↑invHeapN ⊆ E) :
    invHeapInv ={E, E \ ↑invHeapN}=∗ ∀ (l : Loc) (v : Val) (I : Val → Prop), l ↦_I v -∗
      ⌜I v⌝ ∗ l ↦ v ∗ ∀ w, ⌜I w⌝ -∗ l ↦ w ==∗ l ↦_I w ∗ |={E \ ↑invHeapN, E}=> True := by
  unfold invPointsToOwn pointsTo
  iintro #Hinv
  imod Iris.invPointsToOwn_acc_strong hN $$ Hinv with Hacc
  iintro !> %l %v %I Hl
  icases Hacc $$ %l %(some v) %(·.elim False I) Hl with ⟨%HI, Hl, Hclose⟩
  replace HI : I v := HI
  iframe Hl %HI
  iintro %w %HIw Hl
  iapply Hclose $$ %(some w) %HIw Hl

@[rocq_alias heap_lang.inv_pointsto_own_acc]
theorem invPointsToOwn_acc (hN : ↑invHeapN ⊆ E) :
    invHeapInv -∗ l ↦_I v ={E, E \ ↑invHeapN}=∗
      ⌜I v⌝ ∗ l ↦ v ∗ ∀ w, ⌜I w⌝ -∗ l ↦ w ={E \ ↑invHeapN, E}=∗ l ↦_I w := by
  unfold invPointsToOwn pointsTo
  iintro #Hinv Hl
  imod Iris.invPointsToOwn_acc hN $$ Hinv Hl with ⟨%HI, Hl, Hclose⟩
  replace HI : I v := HI
  iframe Hl %HI
  iintro !> %w %HIw Hl
  iapply Hclose $$ %(some w) %HIw Hl

@[rocq_alias heap_lang.inv_pointsto_acc]
theorem invPointsTo_acc (hN : ↑invHeapN ⊆ E) :
    invHeapInv -∗ l ↦_I □ ={E, E \ ↑invHeapN}=∗
      ∃ v, ⌜I v⌝ ∗ l ↦ v ∗ (l ↦ v ={E \ ↑invHeapN, E}=∗ ⌜True⌝) := by
  unfold invPointsTo pointsTo
  iintro #Hinv Hl
  imod Iris.invPointsTo_acc hN $$ Hinv Hl with ⟨%v, %HI, Hl, Hclose⟩
  cases v with
  | none => exact absurd HI id
  | some v =>
    imodintro
    iexists v
    replace HI : I v := HI
    iframe Hl Hclose %HI

end invPointsTo

#rocq_ignore heap_lang.pointsto_def "Rocq sealing auxiliary definition."
#rocq_ignore heap_lang.pointsto_aux "Rocq sealing auxiliary definition."
#rocq_ignore heap_lang.pointsto_unseal "Rocq unsealing lemma."

@[rocq_alias heap_lang.heapGS_gen]
class HeapLangGS (hlc : outParam HasLC) (GF : BundledGFunctors) where
  -- not an instance on purpose to avoid diamonds with IrisGS_gen
  [invGS : InvGS_gen hlc GF]
  heap : genHeapGS Loc (Option Val) GF HeapF
  proph : prophMapGS ProphId (Val × Val) GF ProphMapF
  inv_heap : invHeapGS Loc (Option Val) GF HeapF

attribute [reducible, instance] HeapLangGS.heap
attribute [reducible, instance] HeapLangGS.proph
attribute [reducible, instance] HeapLangGS.inv_heap

instance HeapLangState [HeapLangGS hlc GF] : StateInterp State Observation GF where
  stateInterp σ _ κs _ := iprop% genHeapInterp σ.heap ∗ prophMapInterp κs σ.usedProphId

theorem stateInterp_split [HeapLangGS hlc GF] (σ : State) (ns : Nat)
    (κs : List Observation) (nt : Nat) : iprop%
    stateInterp σ ns κs nt ⊣⊢ genHeapInterp σ.heap ∗ prophMapInterp κs σ.usedProphId :=
  .rfl

theorem prophMapInterp_nil_append [HeapLangGS hlc GF] (κs : List Observation)
    (ps : Std.ExtTreeSet ProphId) : prophMapInterp ([] ++ κs) ps ⊣⊢ prophMapInterp κs ps :=
  .rfl

@[rocq_alias heap_lang.heapGS_irisGS]
instance heapLangInst [HeapLangGS hlc GF] : IrisGS_gen hlc Exp GF where
  invGS := HeapLangGS.invGS
  numLatersPerStep n := 0
  forkPost v := iprop(True)
  stateInterp_mono σ ns obs nt := by
    let := @HeapLangGS.invGS hlc GF _
    iintro $

theorem state_interp_step [HeapLangGS hlc GF] (σ : State) (ns : Nat)
    (κs : List Observation) (nt : Nat) :
    stateInterp (GF := GF) σ ns κs nt ⊢ |==> stateInterp σ (ns + 1) κs nt := bupd_intro

def HeapLangS : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView Loc (Agree (DiscreteO (Option Val))) HeapF)⟩
  | 5 => ⟨constOF (HeapView Loc (Agree (DiscreteO GName)) HeapF)⟩
  | 6 => ⟨constOF MetaUR⟩
  | 7 => ⟨constOF (HeapView ProphId (Agree (DiscreteO (List (Val × Val)))) ProphMapF)⟩
  | 8 => ⟨constOF (Auth (InvHeapMapUR (Option Val) HeapF))⟩
  | _ => ⟨constOF Unit⟩

instance instHeapLangGS_HeapLangS : HeapLangGpreS HasLC.hasLC HeapLangS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  heap_pre := by
    constructor
    · constructor
      exists 4
    · constructor
      exists 5
    · exists 6
  proph_pre := by
    constructor
    · constructor
      exists 7
  inv_heap_pre := by
    constructor
    exists 8

end HeapLangGS

section Adequacy

@[rocq_alias heap_lang.heap_adequacy_gen]
theorem heap_adequacy_gen hlc GF [HeapLangGpreS hlc GF] (e : Exp) σ (φ : Val → Prop)
    (Hwp : ∀ [HeapLangGS hlc GF], ⊢ invHeapInv -∗ (WP e {{ v, ⌜φ v⌝ }})) :
    adequate .NotStuck e σ (fun v _ => φ v) := by
  refine wp_adequacy_gen (hlc := hlc) (GF := GF) .NotStuck e σ φ ?_
  intro inst κs
  imod genHeap_init (GF := GF) (H := HeapF) σ.heap with ⟨%γh, ⟨Hh, _⟩⟩
  imod invHeap_init Loc _ (GF := GF) (H := HeapF) (E:= ⊤) with ⟨%γi, >Hi⟩
  imod (ProphMap.init κs σ.usedProphId) with ⟨%Gproph, Hproph⟩
  letI instHeapLangGS : HeapLangGS hlc GF := ⟨γh, Gproph, γi⟩
  imodintro
  iexists (fun σ κs => iprop% Iris.genHeapInterp σ.heap ∗ Iris.prophMapInterp κs σ.usedProphId)
  iexists (fun _ => iprop(True))
  simp only []
  -- NOTE: iframe %(@Hwp _) does not work here
  ihave $ := (@Hwp _) $$ Hi
  iframe Hproph Hh

@[rocq_alias heap_lang.heap_adequacy]
theorem heap_adequacy GF [HeapLangGpreS HasLC.hasLC GF] (e : Exp) σ (φ : Val → Prop)
    (Hwp : ∀ [HeapLangGS HasLC.hasLC GF], ⊢ invHeapInv -∗ (WP e {{ v, ⌜φ v⌝ }})) :
    adequate .NotStuck e σ (fun v _ => φ v) :=
  heap_adequacy_gen HasLC.hasLC GF e σ φ Hwp

end Adequacy

section Lifting

variable {GF : BundledGFunctors} {hlc : HasLC}
variable [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

open EctxLanguage

theorem wp_rec {f x : Binder} {e : Exp} {vf v : Val}
    (h : vf = (.rec_ f x e)) :
    ▷ WP ((e.subst f vf).subst x v) @ s; E {{ Φ }}
    ⊢ WP hl(&vf &v) @ s; E {{ Φ }} := by
  iintro Hwp; subst h
  iapply wp_pure_step_fupd (Hφ := True.intro)
  dsimp only [step_fupdN]
  iintro !> !> !> -; iframe

@[rocq_alias heap_lang.wp_rec_löb]
theorem wp_rec_löb {f x : Binder} {e : Exp} {Ψ : Val → IProp GF} :
    □ (□ (∀ v, Ψ v -∗ WP hl(v(rec &f &x := &e) &v) @ s; E {{ Φ }}) -∗
      ∀ v, Ψ v -∗ WP ((e.subst f (.rec_ f x e)).subst x v) @ s; E {{ Φ }}) -∗
    ∀ v, Ψ v -∗ WP hl(v(rec &f &x := &e) &v) @ s; E {{ Φ }} := by
  iintro #Hrec
  iloeb as IH
  iintro %v HΨ
  iapply wp_pure_step_later (Hφ := True.intro)
  iintro !> -
  iapply Hrec $$ [] HΨ
  iintro !> %w HΨ
  iapply IH $$ HΨ

@[rocq_alias heap_lang.wp_fork_fupd]
theorem wp_fork_fupd {e : Exp} :
    (▷ |={E}=> (WP e @ s; ⊤ {{ _v, True }} ∗ Φ (hl_val(#())))) ⊢
      WP hl(fork(&e)) @ s; E {{ Φ }} := by
  iintro HeΦ
  iapply wp_lift_atomic_step rfl
  iintro %σ₁ %ns %obs %nt Hσ !>
  icases (stateInterp_split σ₁ ns obs nt).mp $$ Hσ with ⟨Hσ, Hproph⟩
  have Hred : BaseStep.Reducible (hl(fork(&e)), σ₁) :=
    ⟨[], hl(#BaseLit.unit), σ₁, [e], by constructor⟩
  isplitr
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact primStep_reducible_of_baseStep_reducible Hred
  iintro !> %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Heq Hcr
  cases baseStep_of_primStep_of_baseStep_reducible Hred Heq
  obtain rfl : obs' = obs := by simpa using Hsplit.symm
  imod HeΦ with ⟨Hwp, HΦ⟩
  imodintro
  isplitl [Hσ Hproph]
  · iapply (stateInterp_split σ₁ (ns + 1) obs' (nt + [e].length)).mpr
    iframe Hσ Hproph
  isplitr [Hwp]
  · iexists _
    iframe HΦ
    ipureintro; rfl
  · iapply BI.BigSepL.bigSepL_singleton
    iframe Hwp

@[rocq_alias heap_lang.wp_fork]
theorem wp_fork {e : Exp} :
    ▷ Φ (hl_val(#())) -∗
    ▷ WP e @ s; ⊤ {{ _v, True }} -∗
    WP hl(fork(&e)) @ s; E {{ Φ }} := by
  iintro HΦ Hwp
  iapply wp_fork_fupd
  inext
  imodintro
  iframe

@[rocq_alias heap_lang.twp_fork]
theorem twp_fork {e : Exp} :
    WP e @ s; ⊤ [{ _v, True }] -∗
    Φ (hl_val(#())) -∗
    WP hl(fork(&e)) @ s; E [{ Φ }] := by
  iintro Hwp HΦ
  iapply twp.lift_atomic_base_step rfl
  iintro %σ₁ %ns %obs %nt Hσ !>
  isplit
  · ipureintro
    exact ⟨hl(#BaseLit.unit), σ₁, [e], by constructor⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  rcases Hstep
  iframe
  itrivial

/-! ## Multi-cell allocation -/

@[rocq_alias heap_lang.heap_array_to_seq_pointsto]
theorem allocCells_toSeq_pointsTo {l : Loc} {v : Val} {n : Nat} :
    ([∗map] l' ↦ ov ∈ allocCells l n v, Iris.pointsTo l' (DFrac.own 1) ov) ⊢
      [∗list] i ∈ List.range n, l + i ↦ v := by
  induction n with
  | zero => exact BI.BigSepM.bigSepM_empty.1.trans BI.BigSepL.bigSepL_nil.2
  | succ n ih =>
    rw [allocCells_succ, List.range_succ]
    refine (BI.BigSepM.bigSepM_insert get?_allocCells_self).1.trans ?_
    refine .trans ?_ BI.BigSepL.bigSepL_snoc.2
    exact BI.sep_comm.1.trans (BI.sep_mono ih .rfl)

@[rocq_alias heap_lang.heap_array_to_seq_meta]
theorem heapArray_toSeq_metaToken {l : Loc} {vs : List (Option Val)} {n : Nat}
    (hlen : vs.length = n) :
    ([∗map] l' ↦ _ov ∈ heapArray l vs, metaToken l' ⊤) ⊢
      [∗list] i ∈ List.range n, metaToken (l + i) ⊤ := by
  subst n
  induction vs using List.reverseRec generalizing l with
  | nil => exact BI.BigSepM.bigSepM_empty.1.trans BI.BigSepL.bigSepL_nil.2
  | append_singleton vs v ih =>
    rw [heapArray_snoc, List.length_append, List.length_singleton, Nat.add_one, List.range_succ]
    refine (BI.BigSepM.bigSepM_insert (Φ := fun l' _ => iprop(metaToken l' ⊤))
      get?_heapArray_self).1.trans ?_
    refine .trans ?_ BI.BigSepL.bigSepL_snoc.2
    exact BI.sep_comm.1.trans (BI.sep_mono ih .rfl)

@[rocq_alias heap_lang.twp_allocN_seq]
theorem twp_allocN_seq {v : Val} {n : Int} (hn : 0 < n) :
    [{ True }] hl(allocn(#n, &v)) @ s; E
    [{ l, RET hl_val(#(.loc l));
        ([∗list] i ∈ List.range n.toNat, (l + i) ↦ v ∗ metaToken (l + i) ⊤) }] := by
  iintro %Φ - HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  obtain ⟨l, hfresh⟩ := exists_fresh_block σ₁.heap n
  isplit
  · ipureintro
    exact ⟨.ofVal (.lit (.loc l)), σ₁.initHeap l n v, [], .allocNS n v σ₁ l hn hfresh⟩
  iintro %ob %v₂ %σ₂ %efs %Hstep
  rcases Hstep
  rename_i l' _hn' hfresh'
  imod genHeap_alloc_big (allocCells l' n.toNat v) σ₁.heap (allocCells_disjoint hfresh') $$ Hσ
    with ⟨Hσ, Hpts, Htok⟩
  imodintro
  isplit
  · itrivial
  isplit
  · itrivial
  ihave Hσ := genHeapInterp_eqv (.symm _ _ initHeap_heap_eq) $$ Hσ
  isimp only []
  iframe Hσ Hobs
  iexists hl_val(#(BaseLit.loc _))
  isplit; ipureintro; rfl
  iapply HΦ
  iapply BI.BigSepL.bigSepL_sep_eqv.2
  isplitl [Hpts]
  · iapply allocCells_toSeq_pointsTo $$ Hpts
  · iapply heapArray_toSeq_metaToken $$ Htok
    grind

@[rocq_alias heap_lang.wp_allocN_seq]
theorem wp_allocN_seq (v : Val) {n : Int} (hn : 0 < n) :
    {{ True }} hl(allocn(#n, &v)) @ s; E
    {{ l, RET hl_val(#(.loc l));
        ([∗list] i ∈ List.range n.toNat, (l + i) ↦ v ∗ metaToken (l + i) ⊤) }} := by
  iintro %Φ _ HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_allocN_seq hn
  · itrivial
  iintro %l H HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.twp_alloc]
theorem twp_alloc (v : Val) :
    [{ True }] hl(ref(&v)) @ s; E [{ l, RET hl_val(#l); l ↦ v ∗ metaToken l ⊤ }] := by
  iintro %Φ - HΦ
  iapply twp_allocN_seq (by omega)
  · itrivial
  iintro %l H
  iapply HΦ
  simp [BI.BigSepL.bigSepL_singleton.to_eq, show l + 0 = l from loc_add_zero l]
  iframe

@[rocq_alias heap_lang.wp_alloc]
theorem wp_alloc (v : Val) :
    {{ True }} hl(ref(&v)) @ s; E {{ l, RET hl_val(#l); l ↦ v ∗ metaToken l ⊤}} := by
  iintro %Φ _ HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_alloc $$ [//]
  iintro %l H HΦ
  iapply HΦ $$ H

@[rocq_alias heap_lang.twp_load]
theorem twp_load {l : Loc} {q} {v : Val} :
    [{ l ↦{q} v }] hl(!v(#l)) @ s; E [{ RET v; l ↦{q} v }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = v⌝ $$ [Hσ Hpt]
  · ihave >%_ := genHeap_valid $$ [$Hσ $Hpt]
    itrivial
  isplit
  · ipureintro
    exact ⟨.val v, σ₁, [], by constructor; simp [Hpt]⟩
  iintro %κ %e₂ %σ₂ %efs %Hstep
  cases Hstep with | loadS _ v' _ H => ?_
  obtain rfl : v = v' := by grind
  ihave HΦ := HΦ $$ Hpt
  iframe
  itrivial

@[rocq_alias heap_lang.wp_load]
theorem wp_load {l : Loc} {q} {v : Val} :
    {{ ▷ l ↦{q} v }} hl(!v(#l)) @ s; E {{ RET v; l ↦{q} v }} := by
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_load $$ Hpt
  iintro Hpt HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.twp_store]
theorem twp_store {l : Loc} {v v' : Val} :
    [{ l ↦ v' }] hl(v(#l) ← &v) @ s; E [{ RET hl_val(#()); l ↦ v }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = .some (.some v')⌝ $$ [Hσ Hpt]
  · icases genHeap_valid $$ [$Hσ $Hpt] with >%_
    itrivial
  isplit
  · ipureintro
    refine ⟨.val (.lit .unit), σ₁.initHeap l 1 v, [], BaseStep.storeS _ v' _ _ ?_⟩
    grind
  iintro %κ %e₂ %σ₂ %efs %Hstep
  rcases Hstep
  rw [State.initHeap_singleton]
  imod genHeap_update (v₂ := .some v) $$ [$Hσ $Hpt] with ⟨Hσ, Hpt⟩
  ihave HΦ := HΦ $$ Hpt
  iframe
  itrivial

@[rocq_alias heap_lang.wp_store]
theorem wp_store {l : Loc} {v v' : Val} :
    {{ ▷ l ↦ v' }} hl(v(#l) ← &v) @ s; E {{ RET hl_val(#()); l ↦ v }} := by
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_store $$ Hpt
  iintro Hpt HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.twp_cmpxchg_fail]
theorem twp_cmpXchg_fail {l : Loc} {q} {v' v1 v2 : Val} (hne : v' ≠ v1) (hsafe : v'.compareSafe v1) :
    [{ l ↦{q} v' }] hl(cmpXchg(#l, &v1, &v2)) @ s; E
      [{ RET hl_val((&v', #false)); l ↦{q} v' }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = .some (.some v')⌝ $$ [Hσ Hpt]
  · icases genHeap_valid $$ [$Hσ $Hpt] with >%_
    itrivial
  isplit
  · ipureintro
    refine ⟨hl(v((&v', #false))), σ₁, [], .cmpXchgS l v1 v2 v' σ₁ false Hpt hsafe ?_⟩
    simp [hne]
  iintro %κ %e₂ %σ₂ %efs %Hstep
  cases Hstep with | cmpXchgS _ _ _ vl _ b Hget _ Hdec => ?_
  obtain ⟨rfl, rfl⟩ : vl = v' ∧ b = false := by grind
  imodintro
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave HΦ := HΦ $$ Hpt
  iframe
  itrivial

@[rocq_alias heap_lang.wp_cmpxchg_fail]
theorem wp_cmpXchg_fail {l : Loc} {q} {v' : Val} {e1 : Exp} {v1 : Val} {e2 : Exp} {v2 : Val}
    (Heq1 : toVal e1 = .some v1) (Heq2 : toVal e2 = .some v2) (Heq3 : v'.compareSafe v1)
    (Heq4 : decide (v' = v1) = false) :
    {{ ▷ l ↦{q} v' }} hl(cmpXchg(v(#l), &e1, &e2)) @ s; E
    {{ RET hl_val((&v', #false)); l ↦{q} v' }} := by
  rw [show e1 = ToVal.ofVal v1 by grind, show e2 = ToVal.ofVal v2 by grind]
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_cmpXchg_fail (by grind) Heq3 $$ Hpt
  iintro Hpt HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.twp_cmpxchg_suc]
theorem twp_cmpXchg_true {l : Loc} {v' v1 v2 : Val}
    (heq : v' = v1) (hsafe : v'.compareSafe v1) :
    [{ l ↦ v' }] hl(cmpXchg(#l, &v1, &v2)) @ s; E
      [{ RET hl_val((&v', #true)); l ↦ v2 }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = .some (.some v')⌝ $$ [Hσ Hpt]
  · icases genHeap_valid $$ [$Hσ $Hpt] with >%_
    itrivial
  isplit
  · ipureintro
    refine ⟨hl(v((&v', #true))), σ₁.initHeap l 1 v2, [],
      .cmpXchgS l v1 v2 v' σ₁ true Hpt hsafe ?_⟩
    simp [heq]
  iintro %κ %e₂ %σ₂ %efs %Hstep
  cases Hstep with | cmpXchgS _ _ _ vl _ b Hget _ Hdec => ?_
  obtain ⟨rfl, rfl⟩ : vl = v' ∧ b = true := by grind
  simp only [↓reduceIte, Int.toNat_one, List.range_one, List.foldl_cons,
    Int.cast_ofNat_Int, List.foldl_nil]
  rw [loc_add_zero]
  imod genHeap_update (v₂ := .some v2) $$ [$Hσ $Hpt] with ⟨Hσ, Hpt⟩
  ihave HΦ := HΦ $$ Hpt
  iframe
  itrivial

@[rocq_alias heap_lang.wp_cmpxchg_suc]
theorem wp_cmpXchg_true {l : Loc} {v' : Val} {e1 : Exp} {v1 : Val} {e2 : Exp} {v2 : Val}
    (Heq1 : toVal e1 = .some v1) (Heq2 : toVal e2 = .some v2) (Heq3 : v'.compareSafe v1)
    (Heq4 : decide (v' = v1) = true) :
    {{ ▷ l ↦ v' }} hl(cmpXchg(v(#l), &e1, &e2)) @ s; E
    {{ RET hl_val((&v', #true)); l ↦ v2 }} := by
  rw [show e1 = ToVal.ofVal v1 by grind, show e2 = ToVal.ofVal v2 by grind]
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_cmpXchg_true (by grind) Heq3 $$ Hpt
  iintro Hpt HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.twp_free]
theorem twp_free {l : Loc} {v : Val} :
    [{ l ↦ v }] hl(free(#l)) @ s; E [{ RET hl_val(#()); True }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = .some (.some v)⌝ $$ [Hσ Hpt]
  · icases genHeap_valid $$ [$Hσ $Hpt] with >%_
    itrivial
  isplit
  · ipureintro
    refine ⟨.val (.lit .unit), σ₁.initHeap l 1 none, [], .freeS l v σ₁ ?_⟩
    grind
  iintro %κ %e₂ %σ₂ %efs %Hstep
  rcases Hstep
  imod genHeap_update (v₂ := none) $$ [$Hσ $Hpt] with ⟨Hσ, -⟩
  ihave HΦ := HΦ $$ [//]
  rw [State.initHeap_singleton]
  iframe
  itrivial

@[rocq_alias heap_lang.wp_free]
theorem wp_free {l : Loc} {v : Val} :
    {{ ▷ l ↦ v }} hl(free(#l)) @ s; E {{ RET hl_val(#()); True }} := by
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_free $$ Hpt
  iintro - HΦ
  iapply HΦ $$ [//]

@[rocq_alias heap_lang.twp_xchg]
theorem twp_xchg {l : Loc} {v w : Val} :
    [{ l ↦ v }] hl(xchg(#l, &w)) @ s; E [{ RET v; l ↦ w }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = .some (.some v)⌝ $$ [Hσ Hpt]
  · icases genHeap_valid $$ [$Hσ $Hpt] with >%_
    itrivial
  isplit
  · ipureintro
    refine ⟨.val v, σ₁.initHeap l 1 w, [], .xchgS l v w σ₁ ?_⟩
    grind
  iintro %κ %e₂ %σ₂ %efs %Hstep
  cases Hstep with | xchgS _ v' _ _ H => ?_
  obtain rfl : v = v' := by grind
  rw [State.initHeap_singleton]
  imod genHeap_update (v₂ := some w) $$ [$Hσ $Hpt] with ⟨Hσ, Hpt⟩
  ihave HΦ := HΦ $$ Hpt
  iframe
  itrivial

@[rocq_alias heap_lang.wp_xchg]
theorem wp_xchg {l : Loc} {v w : Val} :
    {{ ▷ l ↦ v }} hl(xchg(#l, &w)) @ s; E {{ RET v; l ↦ w }} := by
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_xchg $$ Hpt
  iintro Hpt HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.twp_faa]
theorem twp_faa {l : Loc} {i1 i2 : Int} :
    [{ l ↦ hl_val(#i1) }] hl(faa(#l, #i2)) @ s; E
      [{ RET hl_val(#i1); l ↦ hl_val(#(i1 + i2)) }] := by
  unfold pointsTo
  iintro %Φ Hpt HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨Hσ, Hobs⟩ !>
  ihave %Hpt : ⌜σ₁.get? l = .some (.some (Val.lit (.int i1)))⌝ $$ [Hσ Hpt]
  · icases genHeap_valid $$ [$Hσ $Hpt] with >%_
    itrivial
  isplit
  · ipureintro
    refine ⟨.val (.lit (.int i1)), σ₁.initHeap l 1 (some hl_val(#(i1 + i2))), [],
      .faaS l i1 i2 σ₁ ?_⟩
    grind
  iintro %κ %e₂ %σ₂ %efs %Hstep
  cases Hstep with | faaS _ i1' _ _ H => ?_
  obtain rfl : i1 = i1' := by grind
  rw [State.initHeap_singleton]
  imod genHeap_update (v₂ := some hl_val(#(i1 + i2))) $$ [$Hσ $Hpt]
    with ⟨Hσ, Hpt⟩
  ihave HΦ := HΦ $$ Hpt
  iframe
  itrivial

@[rocq_alias heap_lang.wp_faa]
theorem wp_faa {l : Loc} {i1 i2 : Int} :
    {{ ▷ l ↦ hl_val(#i1) }} hl(faa(#l, #i2)) @ s; E
    {{ RET hl_val(#i1); l ↦ hl_val(#(i1 + i2)) }} := by
  iintro %Φ >Hpt HΦ
  iapply twp.wp_step _ rfl $$ HΦ
  iapply twp_faa $$ Hpt
  iintro Hpt HΦ
  iapply HΦ
  itrivial

@[rocq_alias heap_lang.wp_new_proph]
theorem wp_new_proph :
    {{ True }} hl(newProph()) @ s; E
    {{ pvs p, RET hl_val(#p); proph p pvs }} := by
  iintro %Φ _ HΦ
  iapply wp_lift_atomic_step rfl
  iintro %σ₁ %ns %obs %nt Hσ !>
  icases (stateInterp_split σ₁ ns obs nt).mp $$ Hσ with ⟨Hσ, Hproph⟩
  obtain ⟨pf, Hpf⟩ := Iris.Std.List.fresh σ₁.usedProphId.toList
  have Hpf_contains : ¬ σ₁.usedProphId.contains pf := by
    intro hc; exact Hpf (Std.ExtTreeSet.mem_toList.mpr hc)
  have Hred : BaseStep.Reducible (Exp.newProph, σ₁) :=
    ⟨[], _, _, [], BaseStep.newProphS σ₁ pf Hpf_contains⟩
  isplitr
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact primStep_reducible_of_baseStep_reducible Hred
  iintro !> %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Heq Hcr
  cases baseStep_of_primStep_of_baseStep_reducible Hred Heq
  obtain rfl : obs' = obs := by simpa using Hsplit.symm
  rename_i p' Hp'
  have Hp'_mem : p' ∉ σ₁.usedProphId :=
    fun hmem => Hp' (Std.ExtTreeSet.mem_iff_contains.symm.mp hmem)
  imod ProphMap.new_proph p' σ₁.usedProphId obs' Hp'_mem $$ Hproph with ⟨Hproph', Htok⟩
  imodintro
  simp only [stateInterp]
  iframe Hσ
  isplitl [Hproph']
  · rw [show σ₁.usedProphId.insert p' = {p'} ∪ σ₁.usedProphId by
        ext x; simp [Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.mem_union_iff]]
    iexact Hproph'
  isplitl [HΦ Htok]
  · iexists hl_val(#(BaseLit.prophecy p'))
    isplit
    · ipureintro; simp [toVal]; rfl
    iapply HΦ $$ [$]
  · simp only [Algebra.BigOpL.bigOpL_nil]; itrivial

@[rocq_alias heap_lang.wp_resolve_strong]
theorem wp_resolve_strong {e : Exp} {p : ProphId} {w : Val} {pvs : List (Val × Val)}
    (hatom : Language.Atomic Language.Atomicity.StronglyAtomic e) (hne : toVal e = none) :
    proph p pvs -∗
    (proph p pvs -∗ WP e @ s; E {{ v_e, ∃ pvs', proph p pvs' ∗
      ∀ pvs'', ⌜pvs' = (v_e, w) :: pvs''⌝ -∗ proph p pvs'' -∗ Φ v_e }}) -∗
    WP hl(resolve(&e, v(#p), v(&w))) @ s; E {{ Φ }} := by
  iintro Hp HWPe
  iapply wp_lift_step_fupdN rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases (stateInterp_split σ₁ ns obs nt).mp $$ Hσ with ⟨Hheap, Hpmap⟩
  icases ProphMap.agree obs σ₁.usedProphId p pvs $$ [$Hpmap $Hp] with %Hagree
  ispecialize HWPe $$ Hp
  isimp [wp_unfold.to_eq] at HWPe
  simp only [wp.pre, hne]
  imod HWPe $$ %σ₁ %ns %obs %nt [Hheap Hpmap] with ⟨%Hred_e, HWPe⟩
  · rw [(stateInterp_split _ _ _ _).to_eq]; iframe
  isplitr
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible] at Hred_e ⊢
    refine prim_step_reducible_resolve ?_ Hred_e
    exact Std.ExtTreeSet.mem_iff_contains.mp Hagree.1
  iintro !> %e₂ %σ₂ %eₜ %ob %obs' %Hsplit %Hstep Hcred
  obtain ⟨κ_inner, v_inner, hκ_eq, rfl, Hbase_e⟩ := step_resolve_decompose Hstep
  ispecialize HWPe $$ %_ %σ₂ %eₜ %κ_inner %((p, (v_inner, w)) :: obs')
    [] %(EctxLanguage.primStep_of_baseStep Hbase_e) Hcred
  · ipureintro
    simp [Hsplit, hκ_eq, List.append_assoc]
  iapply step_fupdN_wand $$ HWPe
  iintro HWPe
  imod HWPe with ⟨Hσ_post, HWPval, Hefs⟩
  imod wp_value_fupd'.mp $$ HWPval with ⟨%pvs', Hele, HΦ⟩
  rw [(stateInterp_split _ _ _ _).to_eq]
  icases Hσ_post with ⟨Hheap_e, Hpmap_e⟩
  icombine Hpmap_e Hele as Hcomb
  imod ProphMap.resolve_proph $$ Hcomb with ⟨%pvs'', %hpvs'_eq, Hpmap_e, Hele⟩
  rw [(stateInterp_split _ _ _ _).to_eq]
  iframe
  iapply wp_value'
  iapply HΦ $$ %pvs'' %hpvs'_eq Hele

@[rocq_alias heap_lang.wp_resolve]
theorem wp_resolve {e : Exp} {p : ProphId} {w : Val} {pvs : List (Val × Val)}
    (hatom : Language.Atomic Language.Atomicity.StronglyAtomic e)
    (hne : toVal e = none := by decide) :
    proph p pvs -∗
    WP e @ s; E {{ r, ∀ pvs', ⌜pvs = (r, w) :: pvs'⌝ -∗ proph p pvs' -∗ Φ r }} -∗
    WP hl(resolve(&e, v(#p), v(&w))) @ s; E {{ Φ }} := by
  iintro Hp WPe
  iapply wp_resolve_strong hatom hne $$ Hp
  iintro Hp
  iapply wp_wand $$ WPe
  iintro %r Hcont
  iexists pvs
  iframe Hp
  iexact Hcont

end Lifting

end Iris.HeapLang
