/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergei Stepanenko, Markus de Medeiros
-/
module

public import Iris.HeapLang.Syntax
public import Iris.HeapLang.Notation
public import Iris.HeapLang.Semantics
public import Iris.ProgramLogic.EctxiLanguage
public import Std.Data.ExtTreeMap
public import Std.Data.ExtTreeSet
public import Iris.Std.FromMathlib
public import Iris.Std.GenSetsInstances

@[expose] public section

namespace Iris.HeapLang

open ProgramLogic ProgramLogic.Language FromMathlib EctxItemLanguage EctxLanguage

@[rocq_alias heap_lang.heap_lang.heap_lang_mixin]
instance instEctxItemLanguageExp : EctxItemLanguage Exp ECtxItem State Observation Val where
  baseStep := fun ⟨e, σ⟩ obs ⟨e', σ', eps⟩ => BaseStep e σ obs e' σ' eps
  fillItem := ECtxItem.fill
  fillItem_inj {Ki} := by
    induction Ki with
    | resolveL K _ _ IH =>
      intro e1 e2 h
      simp only [ECtxItem.fill, Exp.resolve.injEq] at h
      exact IH h.1
    | _ =>
      intro e1 e2 h
      simp_all [ECtxItem.fill]
  fillItem_val e Ki h := by
    cases Ki <;> simp_all [ECtxItem.fill, toVal]
  fillItem_no_val_inj Ki₁ Ki₂ hv1 hv2 heq := by
    induction Ki₁ generalizing Ki₂ <;> induction Ki₂
    all_goals simp [ECtxItem.fill] at heq
    all_goals
      repeat' (rcases heq with ⟨_, _⟩)
      simp_all only [toVal, Exp.ofVal]
    all_goals
      grind only
  val_stuck h := by cases h <;> rfl
  base_ctx_step_val {Ki} {e} := by
    induction Ki generalizing e with
    | resolveL K _ _ IH =>
      intro σ obs e' σ' eps h
      cases h with | resolveS _ _ _ _ _ _ _ _ inner _ => exact IH inner
    | _ =>
      intro σ obs e' σ' eps h
      cases h <;> rfl

@[simp]
theorem fillItem_expToVal_none (Ki : ECtxItem) (e : Exp) : toVal (fillItem Ki e) = none := by
  cases Ki <;> rfl

theorem fill_isSome_empty {K : List ECtxItem} {e : Exp}
    (h : (toVal (fill K e)).isSome) : K = [] := by
  cases K with
  | nil => rfl
  | cons Ki K' =>
    rw [fill_cons] at h
    have h2 := EctxLanguage.fill_val (K := K') (e := fillItem Ki e) h
    simp [fillItem_expToVal_none] at h2

@[rocq_alias heap_lang.to_val_fill_some]
theorem toVal_fill_some {K : List ECtxItem} {e : Exp} {v : Val}
    (h : toVal (fill K e) = some v) : K = [] ∧ e = Exp.ofVal v := by
  obtain rfl := fill_isSome_empty (K := K) (e := e) (by simp [h])
  exact ⟨rfl, (coe_of_toVal_eq_some (by simpa using h)).symm⟩

-- The `EctxItemLanguage` instance above bundles what Rocq states as separate HeapLang lemmas and
-- then packages into `heap_lang_mixin`; the generic projections of the class carry the
-- `ectxi_language.v` aliases of the same names.
#rocq_ignore heap_lang.heap_lang.fill_item_inj
  "The `fillItem_inj` field of `instEctxItemLanguageExp`."
#rocq_ignore heap_lang.heap_lang.fill_item_val
  "The `fillItem_val` field of `instEctxItemLanguageExp`."
#rocq_ignore heap_lang.heap_lang.fill_item_no_val_inj
  "The `fillItem_no_val_inj` field of `instEctxItemLanguageExp`."
#rocq_ignore heap_lang.heap_lang.val_base_stuck
  "The `val_stuck` field of `instEctxItemLanguageExp`."
#rocq_ignore heap_lang.heap_lang.base_ctx_step_val
  "The `base_ctx_step_val` field of `instEctxItemLanguageExp`."
#rocq_ignore heap_lang.heap_ectxi_lang
  "`instEctxItemLanguageExp` is at once the mixin and the canonical structure it builds."
#rocq_ignore heap_lang.heap_ectx_lang
  "The generic `EctxItemLanguage.instEctxLanguage` (`EctxLanguageOfEctxi`) at `Exp`."
#rocq_ignore heap_lang.heap_lang
  "The generic `EctxLanguage.instLanguage` (`LanguageOfEctx`) at `Exp`."

local macro "solve_subredex_values" : tactic =>
  `(tactic|
    (apply subredexes_are_values
     intro Ki e_inner heq
     cases Ki <;> cases heq <;> try rfl <;> try done))

-- `subst_vars` is needed for the steps that hand the result expression back as an equation
-- rather than as an index of the `BaseStep` constructor, e.g. the beta step in `instAtomicBeta`.
local macro "solve_atomic" hstep:ident : tactic =>
  `(tactic| (cases baseStep_of_primStep $hstep (by solve_subredex_values)
             subst_vars
             split
             · exact val_irreducible rfl _
             · rfl))

theorem mk_pure_prim_step {e1 e2 : Exp} (hstep : ∀ σ, BaseStep e1 σ [] e2 σ [])
    (hpure : ∀ {σ1 κs e2' σ2 efs}, BaseStep e1 σ1 κs e2' σ2 efs → κs = [] ∧ σ1 = σ2 ∧ e2 = e2' ∧ efs = [])
    (hsub : SubredexesAreValues e1) : PurePrimStep e1 e2 := by
  refine ⟨fun σ => ?_, fun Hstep => ?_⟩
  · exact ⟨e2, σ, [], BaseStep.ContextStep.intro (K := []) (hstep _)⟩
  · exact hpure (baseStep_of_primStep Hstep hsub)

@[rocq_alias heap_lang.into_val_val]
instance instIntoValVal {v : Val} : IntoVal (Exp.val v) v := ⟨rfl⟩

@[rocq_alias heap_lang.as_val_val]
instance instAsValVal {v : Val} : AsVal (Exp.val v) := ⟨v, rfl⟩

#rocq_ignore heap_lang.AsRecV
  "Rocq hides `pure_beta` from definitions via a `Hint Extern`; `instPureExecBeta` only matches \
  a syntactic `rec`, and `wp_rec` unfolds the head with `whnf` itself."
#rocq_ignore heap_lang.AsRecV_recv
  "Rocq hides `pure_beta` from definitions via a `Hint Extern`; `instPureExecBeta` only matches \
  a syntactic `rec`, and `wp_rec` unfolds the head with `whnf` itself."

@[rocq_alias heap_lang.pure_if_true]
instance instPureExecIfTrue : PureExec True 1 hl(if #true then &e1 else &e2) e1 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

@[rocq_alias heap_lang.pure_if_false]
instance instPureExecIfFalse : PureExec True 1 hl(if #false then &e1 else &e2) e2 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

@[rocq_alias heap_lang.pure_case_inl]
instance instPureExecCaseInjl {v e1 e2} :
    PureExec True 1 (Exp.case hl(v(injl(&v))) e1 e2) (.app e1 (.ofVal v)) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

@[rocq_alias heap_lang.pure_case_inr]
instance instPureExecCaseInjr {v e1 e2} :
    PureExec True 1 (Exp.case hl(v(injr(&v))) e1 e2) (.app e2 (.ofVal v)) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

@[rocq_alias heap_lang.pure_injlc]
instance instPureExecInjl {v : Val} : PureExec True 1 hl(injl(&v)) hl(v(injl(&v)))  where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

@[rocq_alias heap_lang.pure_injrc]
instance instPureExecInjr {v : Val} : PureExec True 1 hl(injr(&v)) hl(v(injr(&v)))  where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

@[rocq_alias heap_lang.pure_beta]
instance instPureExecBeta {f x : Binder} {e : Exp} {v : Val} :
    PureExec True 1 hl(v(rec &f &x := &e) &v) ((e.subst f (.rec_ f x e)).subst x v) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp
    · cases hs; simp [*]
    · solve_subredex_values

@[rocq_alias heap_lang.pure_recc]
instance instPureExecRec {f x e} :
    PureExec True 1 hl(rec &f &x := &e) hl(v(rec &f &x := &e)) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

@[rocq_alias heap_lang.pure_fst]
instance instPureExecFst {v1 v2 : Val} : PureExec True 1 hl(fst(v((&v1, &v2)))) v1 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

@[rocq_alias heap_lang.pure_snd]
instance instPureExecSnd {v1 v2 : Val} : PureExec True 1 hl(snd(v((&v1, &v2)))) v2 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

@[rocq_alias heap_lang.pure_pairc]
instance instPureExecPair {v1 v2 : Val} : PureExec True 1 hl((&v1, &v2)) hl(v((&v1, &v2)))  where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

set_option synthInstance.checkSynthOrder false in
@[rocq_alias heap_lang.pure_unop]
instance instPureExecUnOp {op : UnOp} {v v' : Val} :
    PureExec (op.eval v = some v') 1 (Exp.unop op (.ofVal v)) (.ofVal v') where
  pureExec h := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp [*]
    · cases hs; simp_all [UnOp.eval]
    · solve_subredex_values

set_option synthInstance.checkSynthOrder false in
@[rocq_alias heap_lang.pure_binop]
instance instPureExecBinOp {op : BinOp} {v1 v2 v' : Val} :
    PureExec (op.eval v1 v2 = some v') 1
      (Exp.binop op (.ofVal v1) (.ofVal v2)) (.ofVal v') where
  pureExec h := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp [*]
    · cases hs; simp_all [BinOp.eval]
    · solve_subredex_values

-- higher priority than the generic binop instance
@[rocq_alias heap_lang.pure_eqop]
instance (priority := default + 10) instPureExecEqOp {v1 v2 : Val} :
    PureExec (v1.compareSafe v2) 1
      (Exp.binop .eq (.ofVal v1) (.ofVal v2)) (.ofVal (.lit (.bool (v1 == v2)))) where
  pureExec h := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp [BinOp.eval, *]
    · cases hs; simp_all [BinOp.eval]
    · solve_subredex_values

@[rocq_alias heap_lang.rec_atomic]
instance instAtomicRec {s} {f x : Binder} {e : Exp} : Atomic s hl(rec &f &x := &e) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.pair_atomic]
instance instAtomicPair {s} {v1 v2 : Val} : Atomic s hl((&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.injl_atomic]
instance instAtomicInjL {s} {v : Val} : Atomic s hl(injl(&v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.injr_atomic]
instance instAtomicInjR {s} {v : Val} : Atomic s hl(injr(&v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

/-- A more general version of `Skip`. -/
@[rocq_alias heap_lang.beta_atomic]
instance instAtomicBeta {s} {f x : Binder} {v1 v2 : Val} :
    Atomic s hl(v(rec &f &x := v(&v1)) &v2) where
  atomic {σ obs e' σ' eₜ} Hstep := by cases f <;> cases x <;> solve_atomic Hstep

@[rocq_alias heap_lang.unop_atomic]
instance instAtomicUnOp {s} {op : UnOp} {v : Val} : Atomic s (Exp.unop op (.ofVal v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.binop_atomic]
instance instAtomicBinOp {s} {op : BinOp} {v1 v2 : Val} :
    Atomic s (Exp.binop op (.ofVal v1) (.ofVal v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.if_true_atomic]
instance instAtomicIfTrue {s} {v1 : Val} {e2 : Exp} :
    Atomic s hl(if #true then &v1 else &e2) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.if_false_atomic]
instance instAtomicIfFalse {s} {e1 : Exp} {v2 : Val} :
    Atomic s hl(if #false then &e1 else &v2) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.load_atomic]
instance instAtomicLoad {s} {v : Val} : Atomic s hl(!&v) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.store_atomic]
instance instAtomicStore {s} {v1 v2 : Val} : Atomic s hl(&v1 ← &v2) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.fst_atomic]
instance instAtomicFst {s} {v1 : Val} : Atomic s hl(fst(&v1)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.snd_atomic]
instance instAtomicSnd {s} {v1 : Val} : Atomic s hl(snd(&v1)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.alloc_atomic]
instance instAtomicAllocN {s} {v1 v2 : Val} : Atomic s hl(allocn(&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.free_atomic]
instance instAtomicFree {s} {v : Val} : Atomic s hl(free(&v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.xchg_atomic]
instance instAtomicXchg {s} {v1 v2 : Val} : Atomic s hl(xchg(&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.class_instances.faa_atomic]
instance instAtomicFaa {s} {v1 v2 : Val} : Atomic s hl(faa(&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.fork_atomic]
instance instAtomicFork {s} {e : Exp} : Atomic s hl(fork(&e)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.new_proph_atomic]
instance instAtomicNewProph {s} : Atomic s (State := State) Exp.newProph where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

@[rocq_alias heap_lang.cmpxchg_atomic]
instance instAtomicCmpXChg {s} {v1 v2 v3 : Val} : Atomic s hl(cmpXchg(&v1, &v2, &v3)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

theorem primStep_val_baseStep {e : Exp} {σ : State} {obs : List Observation}
    {v : Val} {σ' : State} {efs : List Exp}
    (h : PrimStep.primStep (e, σ) obs (Exp.val v, σ', efs)) :
    BaseStep e σ obs (Exp.val v) σ' efs := by
  generalize hg : (Exp.val v : Exp) = g at h
  obtain ⟨Hbase⟩ := h
  rename_i a b K
  obtain rfl : K = [] := fill_isSome_empty (e := b) (by simp [← hg])
  simp only [EvContext.fill, List.foldl_nil] at hg ⊢
  subst hg
  exact Hbase

attribute [rocq_alias heap_lang.prim_step_to_val_is_base_step] primStep_val_baseStep

@[rocq_alias heap_lang.base_step_to_val]
theorem base_step_to_val_always_to_val
    {e₁ : Exp} {σ₁ₐ : State} {κsₐ : List Observation} {v₂ₐ : Val} {σ₂ₐ : State}
    {efsₐ : List Exp} {σ₁ᵦ : State} {κsᵦ : List Observation}
    {e₂ᵦ : Exp} {σ₂ᵦ : State} {efsᵦ : List Exp}
    (h₁ : BaseStep e₁ σ₁ₐ κsₐ (Exp.val v₂ₐ) σ₂ₐ efsₐ)
    (h₂ : BaseStep e₁ σ₁ᵦ κsᵦ e₂ᵦ σ₂ᵦ efsᵦ) :
    (toVal e₂ᵦ).isSome := by
  cases h₁ <;> cases h₂ <;> simp_all; grind

theorem prim_step_to_val_always_to_val
    {e₁ : Exp} {σ₁ₐ : State} {κsₐ : List Observation} {v₂ₐ : Val} {σ₂ₐ : State}
    {efsₐ : List Exp} {σ₁ᵦ : State} {κsᵦ : List Observation}
    {e₂ᵦ : Exp} {σ₂ᵦ : State} {efsᵦ : List Exp}
    (h₁ : PrimStep.primStep (e₁, σ₁ₐ) κsₐ (Exp.val v₂ₐ, σ₂ₐ, efsₐ))
    (h₂ : PrimStep.primStep (e₁, σ₁ᵦ) κsᵦ (e₂ᵦ, σ₂ᵦ, efsᵦ)) :
    (toVal e₂ᵦ).isSome := by
  refine base_step_to_val_always_to_val (primStep_val_baseStep h₁) (baseStep_of_primStep h₂ ?_)
  intro K e' heq hnv
  rcases base_ctx_step_val (K := K) (e := e') (heq ▸primStep_val_baseStep h₁) with h | h
  · rw [hnv] at h; simp at h
  · exact h

theorem base_step_to_val_atomic {e₁ : Exp} {σ₁ₐ : State} {κsₐ : List Observation} {v₂ₐ : Val}
    {σ₂ₐ : State} {efsₐ : List Exp} (a : Atomicity) (h : BaseStep e₁ σ₁ₐ κsₐ (Exp.val v₂ₐ) σ₂ₐ efsₐ) :
    Atomic (State := State) a e₁ :=
  stronglyAtomic_atomic ⟨prim_step_to_val_always_to_val (primStep_of_baseStep h)⟩

/- TODO: Coq has a `Hint Extern (Atomic _ _) => by eapply base_step_to_val_atomic`.
   No Lean equivalent — `BaseStep` is not a typeclass, so we can't make this
   a real instance. At use sites, manually apply `base_step_to_val_atomic`. -/

theorem base_step_more_proph_ids {e : Exp} {σ : State} {κs : List Observation}
    {e' : Exp} {σ' : State} {efs : List Exp} (h : BaseStep e σ κs e' σ' efs) :
    σ.usedProphId ⊆ σ'.usedProphId := by
  induction h with
  | newProphS _ p _ => intro x hx; rw [Std.ExtTreeSet.mem_insert]; right; exact hx
  | resolveS _ _ _ _ _ _ _ _ _ _ IH => exact IH
  | cmpXchgS _ _ _ _ _ b _ _ _ => cases b <;> intro _ hx <;> exact hx
  | _ => intro _ hx; exact hx

@[rocq_alias heap_lang.step_resolve]
theorem step_resolve {e : Exp} {vp vt : Val} {σ₁ σ₂ : State} {κ : List Observation} {e₂ : Exp} {efs : List Exp}
    [hatom : Atomic .StronglyAtomic e]
    (hprim : PrimStep.primStep (Exp.resolve e (.val vp) (.val vt), σ₁) κ (e₂, σ₂, efs)) :
    BaseStep (Exp.resolve e (.val vp) (.val vt)) σ₁ κ e₂ σ₂ efs := by
  generalize hsrc : Exp.resolve e (.val vp) (.val vt) = src at hprim
  obtain ⟨Hbase⟩ := hprim
  rename_i e₁' e₂' K
  cases K using List.reverseRec with
  | nil => simp only [fill_nil] at hsrc ⊢; subst hsrc; exact Hbase
  | append_singleton K' Ki ih =>
    clear ih
    exfalso
    cases Ki <;>
      simp only [fillItem, ECtxItem.fill, fill_append, fill_cons, fill_nil,
        Exp.resolve.injEq, reduceCtorEq] at hsrc
    case resolveL K_inner _ _ =>
      suffices hp : PrimStep.primStep (e, σ₁) κ (fillItem K_inner (fill K' e₂'), σ₂, efs) by
        exact absurd (hatom.atomic hp) (by simp [fillItem_expToVal_none])
      rw [hsrc.1]
      exact fill_primStep [K_inner] (fill_primStep K' (primStep_of_baseStep Hbase))
    case resolveM => exact baseStep_fill_eq_val_absurd Hbase hsrc.2.1
    case resolveR => exact baseStep_fill_eq_val_absurd Hbase hsrc.2.2

theorem prim_step_resolve_of_inner {e : Exp} {σ σ_e : State} {κ_e : List Observation}
    {v_e w : Val} {efs_e : List Exp} {p : ProphId} (Hbase_e : BaseStep e σ κ_e (.val v_e) σ_e efs_e)
    (hp_contains : σ.usedProphId.contains p) :
    PrimStep.primStep (Exp.resolve e (.val (.lit (.prophecy p))) (.val w), σ)
        (κ_e ++ [(p, (v_e, w))]) (Exp.val v_e, σ_e, efs_e) :=
  primStep_of_baseStep (BaseStep.resolveS p v_e e σ w σ_e κ_e efs_e Hbase_e hp_contains)

theorem step_resolve_decompose {e : Exp} {p : ProphId} {w : Val} {σ₁ σ₂ : State} {κ : List Observation}
    {e₂ : Exp} {efs : List Exp} [hatom : Atomic .StronglyAtomic e]
    (hstep : PrimStep.primStep (Exp.resolve e (.val (.lit (.prophecy p))) (.val w), σ₁) κ (e₂, σ₂, efs)) :
    ∃ (κ_inner : List Observation) (v_inner : Val),
      κ = κ_inner ++ [(p, (v_inner, w))] ∧
      e₂ = Exp.val v_inner ∧
      BaseStep e σ₁ κ_inner (.val v_inner) σ₂ efs :=
  match step_resolve hstep with
  | .resolveS _ v_n _ _ _ _ κs_n _ hb _ => ⟨κs_n, v_n, rfl, rfl, hb⟩

@[rocq_alias heap_lang.resolve_reducible]
theorem resolve_reducible {e : Exp} {σ : State} {p : ProphId} {v : Val}
    [hatom : Atomic .StronglyAtomic e] (hred : BaseStep.Reducible (e, σ))
    (hin : σ.usedProphId.contains p) :
    BaseStep.Reducible (Exp.resolve e (.val (.lit (.prophecy p))) (.val v), σ) := by
  obtain ⟨κ, e', σ', efs, hstep⟩ := hred
  obtain ⟨w', rfl⟩ : ∃ w', e' = Exp.val w' := by
    have hval : (toVal e').isSome := hatom.atomic (primStep_of_baseStep hstep)
    cases e' with | val w' => exact ⟨w', rfl⟩ | _ => simp [toVal] at hval
  refine ⟨κ ++ [(p, (w', v))], Exp.val w', σ', efs, ?_⟩
  exact .resolveS p w' e σ v σ' κ efs hstep hin

theorem prim_step_reducible_resolve {e : Exp} {σ : State} {p : ProphId} {w : Val}
    [hatom : Atomic .StronglyAtomic e] (hp_contains : σ.usedProphId.contains p)
    (hred : PrimStep.Reducible (e, σ)) :
    PrimStep.Reducible (Exp.resolve e (.val (.lit (.prophecy p))) (.val w), σ) := by
  obtain ⟨κ, e', σ', efs, hprim⟩ := hred
  obtain ⟨v, rfl⟩ : ∃ v, e' = Exp.val v := by
    match e', (hatom.atomic hprim) with | .val v, _ => exact ⟨v, rfl⟩
  exact primStep_reducible_of_baseStep_reducible
    (resolve_reducible ⟨κ, _, σ', efs, primStep_val_baseStep hprim⟩ hp_contains)

theorem prim_step_more_proph_ids {e : Exp} {σ : State} {κs : List Observation} {e' : Exp}
    {σ' : State} {efs : List Exp} (h : PrimStep.primStep (e, σ) κs (e', σ', efs)) :
    σ.usedProphId ⊆ σ'.usedProphId := by
  obtain ⟨hbase⟩ := h
  exact base_step_more_proph_ids hbase

/-- A `resolve` whose subexpression cannot step cannot step either: the only base step of a
`resolve` runs its subexpression to a value, and a step inside an evaluation context is a step of
the subexpression. -/
@[rocq_alias heap_lang.irreducible_resolve]
theorem irreducible_resolve {e : Exp} {v1 v2 : Val} {σ : State}
    (H : PrimStep.Irreducible (e, σ)) :
    PrimStep.Irreducible (Exp.resolve e (.val v1) (.val v2), σ) := by
  intro obs e' σ' eₜ hstep
  generalize hsrc : Exp.resolve e (.val v1) (.val v2) = src at hstep
  obtain ⟨Hbase⟩ := hstep
  rename_i e₁' e₂' K
  cases K using List.reverseRec with
  | nil =>
    simp only [fill_nil] at hsrc; subst hsrc
    cases Hbase with | resolveS _ _ _ _ _ _ _ _ hb _ => exact H _ _ _ _ (primStep_of_baseStep hb)
  | append_singleton K' Ki =>
    cases Ki <;>
      simp only [fill_append, fill_cons, fill_nil, fillItem, ECtxItem.fill,
        Exp.resolve.injEq, reduceCtorEq] at hsrc
    case resolveL =>
      exact H obs _ σ' eₜ (BaseStep.ContextStep.ofBaseStep' (K' ++ [_])
        (by simp only [fill_append, fill_cons, fill_nil]; exact hsrc.1.symm) rfl Hbase)
    case resolveM => exact baseStep_fill_eq_val_absurd Hbase hsrc.2.1
    case resolveR => exact baseStep_fill_eq_val_absurd Hbase hsrc.2.2

/-- `resolve e &vp &vt` is atomic whenever its subexpression `e` is strongly
atomic: any step of the whole expression is a `resolveS` base step, which runs
`e` to a value and produces a value. Mirrors `resolve_atomic` in Rocq. -/
@[rocq_alias heap_lang.resolve_atomic]
instance instAtomicResolve {s} {e : Exp} {vp vt : Val} [hatom : Atomic .StronglyAtomic e] :
    Atomic s (Exp.resolve e (.val vp) (.val vt)) where
  atomic {σ obs e' σ' eₜ} Hstep := by
    cases step_resolve Hstep with
    | resolveS _ v _ _ _ _ _ _ _ _ =>
      cases s
      · exact val_irreducible rfl _
      · rfl

end Iris.HeapLang
