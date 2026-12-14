/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvin Tang
-/
module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Iris

@[expose] public section

noncomputable section

open Iris

theorem isSucc_iff_covBy {α : Type _} [LT α] {a b : α} : IsSucc a b ↔ a ⋖ b :=
  ⟨fun h => ⟨h.1, fun c h1 h2 => h.2 ⟨c, h1, h2⟩⟩, fun h => ⟨h.1, fun ⟨_, h1, h2⟩ => h.2 h1 h2⟩⟩

def succOrderWeakCase {α : Type _} [LinearOrder α] [SuccOrder α] [NoMaxOrder α] (n : α) :
    (Σ' m, IsSucc m n) ⊕' ∀ m sm, m < n → IsSucc m sm → sm < n :=
  letI : Decidable (∃ m, n = Order.succ m) := Classical.propDecidable _
  if h : ∃ m, n = Order.succ m then
    .inl ⟨h.choose, isSucc_iff_covBy.mpr (Order.succ_eq_iff_covBy.mp h.choose_spec.symm)⟩
  else .inr fun m _ hm hs => by
    obtain rfl := Order.succ_eq_iff_covBy.mpr (isSucc_iff_covBy.mp hs)
    exact lt_of_le_of_ne (Order.succ_le_of_lt hm) fun he => h ⟨m, he.symm⟩

instance ordinalSIdx : SIdx Ordinal where
  toLT := inferInstance
  toLE := inferInstance
  toZero := inferInstance
  lt_trans := lt_trans
  lt_wf := Ordinal.lt_wf
  lt_trichotomyT n m :=
    if h : n < m then by left; exact h
    else if h' : m < n then by right; right; exact h'
    else by right; left; exact le_antisymm (not_lt.mp h') (not_lt.mp h)
  le_lteq := le_iff_lt_or_eq
  not_lt_zero _ := by simp
  weak_case := succOrderWeakCase

instance ordinalSIdxSucc : SIdxSucc Ordinal where
  succ := Order.succ
  succ_isSucc n := isSucc_iff_covBy.mpr (Order.covBy_succ n)

theorem Ordinal.noMaxOrder_toType {κ : Ordinal} (hκ : Order.IsSuccLimit κ) :
    NoMaxOrder κ.ToType := by
  apply Ordinal.isSuccPrelimit_type_lt_iff.mp
  simp only [Ordinal.type_toType, hκ.isSuccPrelimit]

@[reducible]
def ordinalToTypeSIdx (κ : Ordinal) (hκ : Order.IsSuccLimit κ) : SIdx κ.ToType :=
  haveI : Nonempty κ.ToType := Ordinal.nonempty_toType_iff.mpr hκ.pos.ne'
  letI : OrderBot κ.ToType := WellFoundedLT.toOrderBot κ.ToType
  haveI := Ordinal.noMaxOrder_toType hκ
  {
    toLT := inferInstance
    toLE := inferInstance
    toZero := ⟨⊥⟩
    lt_trans := lt_trans
    lt_wf := wellFounded_lt
    lt_trichotomyT n m :=
      if h : n < m then by left; exact h
      else if h' : m < n then by right; right; exact h'
      else by right; left; exact le_antisymm (not_lt.mp h') (not_lt.mp h)
    le_lteq := le_iff_lt_or_eq
    not_lt_zero _ := not_lt_bot
    weak_case := succOrderWeakCase
  }

@[reducible]
def ordinalToTypeSIdxSucc (κ : Ordinal) (hκ : Order.IsSuccLimit κ) :
    @SIdxSucc κ.ToType (ordinalToTypeSIdx κ hκ) :=
  letI := ordinalToTypeSIdx κ hκ
  haveI := Ordinal.noMaxOrder_toType hκ
  { succ := Order.succ
    succ_isSucc n := isSucc_iff_covBy.mpr (Order.covBy_succ n) }

theorem limit_iff_isSuccLimit {o : Ordinal} : SIdx.Limit o ↔ Order.IsSuccLimit o := by
  constructor
  · intro h
    constructor
    · exact not_isMin_iff.mpr ⟨0, h.limit_lt_0⟩
    · intro b hb
      apply hb.right (Order.lt_succ b) (h.succ_lt b hb.left)
  · intro h
    constructor
    · intro m _ hm hs
      obtain rfl := Order.succ_eq_iff_covBy.mpr (isSucc_iff_covBy.mp hs)
      exact h.succ_lt hm
    · exact h.pos.ne'
