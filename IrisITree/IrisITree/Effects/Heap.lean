/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunsong Yang, Michael Sammler
-/

module

public import IrisITree.Effects.State
public import IrisITree.Effects.Demonic
public import IrisITree.Effects.Fail
public import ITree.Effects.Heap
public import Iris.BI.BigOp.BigSepList
public import Iris.Instances.Lib.GhostMap
public import Iris.Instances.Lib.Invariants
public import Iris.Std.HeapInstances

public section

local stepindex Nat

-- A heap from [loc]s to [option val]s, with [None] representing deallocated locations.

namespace IrisITree

open Iris BI ITree Effects

/-- The heap's map type as a functor in the value type. Typing a heap as
  `heapF Loc (Option Val)` lets `[∗map]` infer the map type (like upstream's `HeapF`). -/
abbrev heapF (Loc : Type) [Ord Loc] : Type → Type := (Std.ExtTreeMap Loc · compare)

class heapHGpreS (GF : BundledGFunctors) (Loc Val : Type)
    [Ord Loc] [Std.TransOrd Loc] [Std.LawfulEqOrd Loc] where
  heapH_ghost_varG : GhostMapG GF Loc (Option Val) (heapF Loc)

attribute [reducible, instance] heapHGpreS.heapH_ghost_varG

class heapHGS (GF : outParam <| BundledGFunctors) (Loc Val : outParam <| Type _)
    [Ord Loc] [Std.TransOrd Loc] [Std.LawfulEqOrd Loc] extends heapHGpreS GF Loc Val where
  heapH_heap_name : GName
  heapH_inv_name_postfix : String

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
variable {Loc Val : Type} [Ord Loc] [Std.TransOrd Loc] [Std.LawfulEqOrd Loc]
variable [G : heapHGS GF Loc Val]

open heapHGS

/-- The namespace of the invariant that holds half of the heap authority. -/
def heapH_inv_name : Namespace := (nroot.@"heapH").@heapH_inv_name_postfix

def pointsto (l : Loc) (v : Option Val) (dq : DFrac) : IProp GF :=
  ghost_map_elem heapH_heap_name dq l v

notation:50 l:50 " ↦? " v:50 => pointsto l v (DFrac.own 1)
notation:50 l:50 " ↦{" dq "}? " v:50 => pointsto l v dq
notation:50 l:50 " ↦ " v:50 => pointsto l (some v) (DFrac.own 1)
notation:50 l:50 " ↦{" dq "} " v:50 => pointsto l (some v) dq

private abbrev heapAuth (q : Qp) (σ : heapE.T Loc Val) : IProp GF :=
  ghost_map_auth (H := heapF Loc) G.heapH_heap_name (.own <| q) σ

-- Borrow the second half across a read/modify/write sequence to keep the heap stable.
def heap_inv : IProp GF :=
  inv heapH_inv_name iprop(∃ σ, heapAuth (.half 1) σ)

instance heap_inv_persistent : Persistent heap_inv := by
  unfold heap_inv
  infer_instance

def stateInterp_heap (σ : heapE.T Loc Val) : IProp GF :=
  iprop% heapAuth (.half 1) σ ∧ heap_inv

def heapH : IHandler (IProp GF) (heapE Loc Val) :=
  stateH stateInterp_heap

section initialization

variable [Gpre : heapHGpreS GF Loc Val] [DecidableEq Loc]

omit G in
theorem heapH_init (σ : heapF Loc (Option Val)) :
    ⊢ |={∅}=> ∃ _ : heapHGS GF Loc Val,
      heap_inv ∗ stateInterp_heap σ ∗ [∗map] k ↦ v ∈ σ, k ↦? v := by
  imod ghost_map_alloc σ with ⟨%γ, ⟨Hauth, Hauth'⟩, Hfrag⟩
  letI G : heapHGS GF Loc Val := { heapH_heap_name := γ, heapH_inv_name_postfix := "" }
  imod (inv_alloc heapH_inv_name ∅ (∃ σ, heapAuth (.half 1) σ)) $$ [$Hauth'] with #Hinv
  imodintro
  unfold stateInterp_heap pointsto heap_inv
  iframe Hinv Hfrag Hauth

end initialization

section heap_rules

variable {E : Effect} {H : IHandler (IProp GF) E}
  [heapE Loc Val -< E] [InH heapH H]

theorem wpi_storeOpt_strong Ms Me {l : Loc} {v} (v' : Option Val) (Φ : Option Val → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    l ↦? v -∗
    (l ↦? v' -∗ |={Ms, Me}=> Φ v) -∗
    WPi (storeOpt l v') @> H; Ms,Me {{ Φ }} := by
  iintro %Hmask Hpt Hwand
  unfold pointsto storeOpt
  iapply wpi_bind_strong
  iapply wpi_get
  unfold stateInterp_heap heap_inv
  iintro %σ ⟨Hauth, #Hinv⟩
  imod inv_acc_timeless Hmask $$ Hinv with ⟨⟨%σ', Hborrowed⟩, Hclose⟩
  icases ghost_map_auth_agree $$ Hauth Hborrowed with %rfl
  imodintro
  iframe Hauth Hinv
  ihave %Hlookup := ghost_map_lookup $$ Hborrowed Hpt
  rw [show σ[l]? = some v from Hlookup, Option.join_some,
    show σ.insert l v' = Std.PartialMap.insert (M := heapF Loc) σ l v' by
      ext k
      simp only [Std.PartialMap.insert, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_alter]]
  iapply wpi_bind_strong
  iapply wpi_set
  unfold stateInterp_heap heap_inv
  iintro %current ⟨Hauth, $⟩
  icases ghost_map_auth_agree $$ Hborrowed Hauth with %rfl
  icombine Hborrowed Hauth as Hauth
  imod ghost_map_update v' $$ Hauth Hpt with ⟨⟨Hborrowed, $⟩, Hpt⟩
  imod Hclose $$ [$Hborrowed] with -
  imodintro
  iapply wpi_pure_fupd
  iapply Hwand $$ Hpt

theorem wpi_storeOpt M {l : Loc} {v} (v' : Option Val) (Φ : Option Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦? v -∗
    (l ↦? v' -∗ Φ v) -∗
    WPi (storeOpt l v') @> H; M {{ Φ }} := by
  iintro %Hmask Hpt Hwand
  iapply wpi_storeOpt_strong M M _ _ Hmask $$ Hpt
  iintro Hpt !>
  iapply Hwand $$ [$]

theorem wpi_store?_strong Ms Me {l : Loc} {v : Option Val} (v' : Val) (Φ : Option Val → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    l ↦? v -∗
    (l ↦ v' -∗ |={Ms, Me}=> Φ v) -∗
    WPi (store? l v') @> H; Ms,Me {{ Φ }} :=
  wpi_storeOpt_strong Ms Me (some v') Φ

theorem wpi_store? M (l : Loc) (v : Option Val) (v' : Val) (Φ : Option Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦? v -∗
    (l ↦ v' -∗ Φ v) -∗
    WPi (store? l v') @> H; M {{ Φ }} :=
  wpi_storeOpt M (some v') Φ

theorem wpi_load?_strong Ms Me {l : Loc} {v : Val} {dq : DFrac} (Φ : Option Val → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    l ↦{dq} v -∗
    (l ↦{dq} v ={Ms,Me}=∗ Φ (some v)) -∗
    WPi (load? l) @> H; Ms,Me {{ Φ }} := by
  iintro %Hmask Hpt Hwand
  unfold pointsto load?
  iapply wpi_bind
  iapply wpi_get
  unfold stateInterp_heap
  iintro %σ ⟨Hauth, #Hinv⟩
  ihave %Hlookup := ghost_map_lookup $$ Hauth Hpt
  rw [show σ[l]? = some (some v) from Hlookup, Option.join_some]
  iframe Hauth Hinv
  imodintro
  iapply wpi_pure_fupd
  iapply Hwand $$ [$]

theorem wpi_load? M {l : Loc} {v : Val} {dq : DFrac} (Φ : Option Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦{dq} v -∗
    (l ↦{dq} v -∗ Φ (some v)) -∗
    WPi (load? l) @> H; M {{ Φ }} := by
  iintro %Hmask Hpt Hwand
  iapply wpi_load?_strong _ _ _ Hmask $$ Hpt
  iintro Hpt !>
  iapply Hwand $$ [$]
section fail

variable [failE -< E]

theorem wpi_store!_strong Ms Me {l : Loc} {v} (v' : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    l ↦ v -∗
    (l ↦ v' -∗ |={Ms,Me}=> Φ v) -∗
    WPi (store! l v') @> H; Ms, Me {{ Φ }} := by
  iintro %Hmask Hpt Hwand; unfold store!
  iapply wpi_bind
  iapply wpi_store?_strong _ _ _ _ Hmask $$ Hpt
  iintro Hpt !>
  iapply wpi_pure_fupd
  iapply Hwand $$ [$]

theorem wpi_store! M {l : Loc} {v} (v' : Val) (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦ v -∗
    (l ↦ v' -∗ Φ v) -∗
    WPi (store! l v') @> H; M {{ Φ }} := by
  iintro %Hmask Hpt Hwand
  iapply wpi_store!_strong M M _ _ Hmask $$ Hpt
  iintro Hpt !>
  iapply Hwand $$ [$]

theorem wpi_load!_strong Ms Me {l : Loc} {v : Val} {dq : DFrac} (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    l ↦{dq} v -∗
    (l ↦{dq} v -∗ |={Ms,Me}=> Φ v) -∗
    WPi (load! l) @> H; Ms,Me {{ Φ }} := by
  iintro %Hmask Hpt Hwand; unfold load!
  iapply wpi_bind
  iapply wpi_load?_strong _ _ _ Hmask $$ Hpt
  iintro Hpt !>
  iapply wpi_pure_fupd
  iapply Hwand $$ Hpt

theorem wpi_load! M {l : Loc} {v : Val} {dq : DFrac} (Φ : Val → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    l ↦{dq} v -∗
    (l ↦{dq} v -∗ Φ v) -∗
    WPi (load! l) @> H; M {{ Φ }} := by
  iintro %Hmask Hpt Hwand
  iapply wpi_load!_strong M M _ Hmask $$ Hpt
  iintro Hpt !>; iapply Hwand $$ [$]

end fail

section alloc

variable [LawfulLoc Loc] [demonicE Loc -< E] [InH (demonicH Loc) H]

theorem wpi_allocN_strong Ms Me (n : Nat) (v : Val) (Φ : Loc → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    (∀ l : Loc, ([∗list] i ∈ .range n, (l + Int.ofNat i) ↦ v) -∗ |={Ms,Me}=> Φ l) -∗
    WPi (allocN n v) @> H; Ms,Me {{ Φ }} := by
  iintro %Hmask Hwand; unfold allocN
  iapply wpi_bind_strong
  iapply wpi_get
  unfold stateInterp_heap heap_inv
  iintro %σ ⟨Hauth, #Hinv⟩
  imod inv_acc_timeless Hmask $$ Hinv with ⟨⟨%σ', Hborrowed⟩, Hclose⟩
  icases ghost_map_auth_agree $$ Hauth Hborrowed with %rfl
  imodintro
  iframe Hauth Hinv
  iapply wpi_bind
  iapply wpi_demonic
  iintro %⟨l, Hfree⟩; simp only
  letI entries := (List.range n).map fun (i : Nat) => (l + (i : Int), some v)
  letI σnew := Std.PartialMap.ofList (M := heapF Loc) entries.reverse

  rw [show σ.insertMany entries = Std.PartialMap.union (M := heapF Loc) σnew σ by
    simp only [Std.ExtTreeMap.insertMany_list_eq_foldl, σnew, Std.PartialMap.ofList,
      List.foldr_reverse]
    refine (congrArg (entries.foldl _)
      (Std.LawfulPartialMap.union_empty_left (M := heapF Loc) (m := σ))).symm.trans ?_
    refine List.foldl_hom (Std.PartialMap.union (M := heapF Loc) · σ) fun _ _ => ?_
    refine Eq.trans ?_ (Std.LawfulPartialMap.union_insert_left (M := heapF Loc))
    exact Std.ExtTreeMap.ext_getElem? fun _ => by dsimp only [Union.union, Std.PartialMap.insert]; grind]
  iapply wpi_bind_strong
  iapply wpi_set
  unfold stateInterp_heap heap_inv
  iintro %current ⟨Hauth, -⟩
  icases ghost_map_auth_agree $$ Hborrowed Hauth with %rfl
  icombine Hborrowed Hauth as Hauth
  imod (ghost_map_insert_big σnew) $$ Hauth with ⟨⟨Hborrowed, $⟩, Hpts⟩
  · intro k ⟨hnew, hold⟩
    change σ[k]?.isSome = true at hold
    grind [Option.isSome_iff_exists, → Iris.Std.LawfulFiniteMap.mem_of_mem_ofList]
  imod Hclose $$ [$Hborrowed] with -
  imodintro
  iframe Hinv
  iapply wpi_pure_fupd
  iapply Hwand
  unfold pointsto
  ihave Hpts := (BigSepM.bigSepM_ofList ?_).mp $$ Hpts
  · simp only [Iris.Std.NoDupKeys, entries, List.map_reverse, List.map_map,
      List.nodup_iff_pairwise_ne, List.pairwise_reverse, List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    grind [show compare (l + (j : Int)) (l + (i : Int)) = .gt by
      rw [show (j : Int) = (i : Int) + (1 + ((j - i - 1 : Nat) : Int)) by omega,
        ← LawfulLoc.add_nat_inj, LawfulLoc.add_pos_gt]]
  rw [(BigSepL.bigSepL_perm (List.reverse_perm entries)).to_eq]
  rw [BigSepL.bigSepL_map]
  iframe

theorem wpi_allocN M (n : Nat) (v : Val) (Φ : Loc → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    (∀ l : Loc, ([∗list] i ∈ .range n, (l + Int.ofNat i) ↦ v) -∗ Φ l) -∗
    WPi (allocN n v) @> H; M {{ Φ }} := by
  iintro %Hmask Hwand
  iapply wpi_allocN_strong M M _ _ _ Hmask
  iintro %loc Hl !>
  iapply Hwand $$ [$]

theorem wpi_alloc_strong Ms Me (v : Val) (Φ : Loc → IProp GF) :
    ↑heapH_inv_name ⊆ Ms →
    (∀ l, l ↦ v -∗ |={Ms,Me}=> Φ l) -∗
    WPi (alloc v) @> H; Ms,Me {{ Φ }} := by
  iintro %Hmask Hwand; unfold alloc
  iapply wpi_allocN_strong Ms Me 1 v Φ Hmask
  iintro %l Hpts
  simp only [Int.ofNat_eq_natCast, List.range_one, Algebra.BigOpL.bigOpL_cons,
    Int.cast_ofNat_Int, Algebra.BigOpL.bigOpL_nil]
  icases Hpts with ⟨Hpt, -⟩
  rw [LawfulLoc.add_zero l]
  iapply Hwand $$ [$]

theorem wpi_alloc M (v : Val) (Φ : Loc → IProp GF) :
    ↑heapH_inv_name ⊆ M →
    (∀ l, l ↦ v -∗ Φ l) -∗
    WPi (alloc v) @> H; M {{ Φ }} := by
  iintro %Hmask Hwand
  iapply wpi_alloc_strong M M _ _ Hmask
  iintro %loc Hloc !>
  iapply Hwand $$ [$]

end alloc

end heap_rules

section exec

instance heapEH_adequate :
    SEHandlerAdequate heapH (heapEH Loc Val) where
  inv := stateInterp_heap
  adequate := by exact (stateEH_adequate stateInterp_heap).adequate

end exec

end IrisITree
