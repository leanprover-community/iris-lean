/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
module

public import Iris.BI
public import Iris.Instances
public import Iris.HeapLang.Notation
public import Iris.HeapLang.ProofMode
public import Iris.HeapLang.Instances
public import Iris.ProgramLogic.TotalWeakestPre

/-! Tests for the WP tactics on total weakest preconditions `WP e [{ Φ }]`. As in Rocq, the
tactics are the ones used for `WP e {{ Φ }}`; on a total WP they use the `tac_twp_*` lemmas, and
the heap tactics strip no `▷`, since a total step has none. -/

namespace Iris.HeapLang

variable {hlc} {GF : BundledGFunctors} [ι : HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}

section pure

example : ⊢@{IProp GF} WP hl(#1 + #2) @ s ; E [{ w, ⌜w = hl_val(#3)⌝ }] := by
  wp_pures
  imodintro
  itrivial

example : ⊢@{IProp GF} WP hl(let x := #1; x + #1) @ s ; E [{ w, ⌜w = hl_val(#2)⌝ }] := by
  wp_let
  wp_binop
  imodintro
  itrivial

/-- trace:
hlc : HasLC
GF : BundledGFunctors
ι : HeapLangGS hlc GF
s : Stuckness
E : CoPset
Φ : Val → IProp GF
⊢ ⏎
  ⊢ WP hl((#0 + #1)) @ s ; E [{ v, WP hl((v(&v) + #2)) @ s ; E [{ Φ }] }]
-/
#guard_msgs (trace, drop error) in
example : ⊢ WP hl((#0 + #1) + #2) @ s ; E [{ Φ }] := by
  istart
  wp_bind (#0 + #1)
  trace_state

end pure

section heap

example {l : Loc} {v : Val} :
    (l ↦ some v) ∗ ((l ↦ some v) -∗ Φ v) ⊢ WP hl(!v(#l)) @ s ; E [{ Φ }] := by
  iintro ⟨Hpt, HΦ⟩
  wp_load
  imodintro
  iapply HΦ $$ Hpt

-- the load inside an evaluation context
example {l : Loc} :
    (l ↦ some hl_val(#2)) ⊢
      WP hl(#1 + !v(#l)) @ s ; E [{ w, ⌜w = hl_val(#3)⌝ ∗ (l ↦ some hl_val(#2)) }] := by
  iintro Hpt
  wp_load
  wp_binop
  imodintro
  iframe Hpt
  itrivial

-- a total step strips no `▷`, so a later-guarded points-to cannot be used
/-- error: wp_load: cannot find a points-to hypothesis for l ↦{?_} _ -/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
example {l : Loc} {v : Val} :
    ▷ (l ↦ some v) ⊢ WP hl(!v(#l)) @ s ; E [{ Φ }] := by
  iintro Hpt
  wp_load

example {l : Loc} {v v' : Val} :
    (l ↦ some v) ⊢ WP hl(v(#l) ← &v'; !v(#l)) @ s ; E [{ w, ⌜w = v'⌝ ∗ l ↦ some v' }] := by
  iintro Hpt
  wp_store
  wp_load
  imodintro
  iframe Hpt
  itrivial

example {l : Loc} {v v' : Val} :
    (l ↦ some v) ∗ ((l ↦ some v') -∗ Φ v) ⊢ WP hl(xchg(#l, &v')) @ s ; E [{ Φ }] := by
  iintro ⟨Hpt, HΦ⟩
  wp_xchg
  imodintro
  iapply HΦ $$ Hpt

example {l : Loc} {z1 z2 : Int} :
    (l ↦ some hl_val(#z1)) ∗ ((l ↦ some hl_val(#(z1 + z2))) -∗ Φ hl_val(#z1)) ⊢
      WP hl(faa(#l, #z2)) @ s ; E [{ Φ }] := by
  iintro ⟨Hpt, HΦ⟩
  wp_faa
  imodintro
  iapply HΦ $$ Hpt

example {l : Loc} :
    (l ↦ some hl_val(#1)) ∗ ((l ↦ some hl_val(#2)) -∗ Φ hl_val((#1, #true))) ⊢
      WP hl(cmpXchg(v(#l), v(#1), v(#2))) @ s ; E [{ Φ }] := by
  iintro ⟨Hpt, HΦ⟩
  wp_cmpxchg_suc
  imodintro
  iapply HΦ $$ Hpt

example {l : Loc} :
    (l ↦ some hl_val(#1)) ∗ ((l ↦ some hl_val(#1)) -∗ Φ hl_val((#1, #false))) ⊢
      WP hl(cmpXchg(v(#l), v(#0), v(#2))) @ s ; E [{ Φ }] := by
  iintro ⟨Hpt, HΦ⟩
  wp_cmpxchg_fail
  imodintro
  iapply HΦ $$ Hpt

example {l : Loc} {v v1 v2 : Val} (hsafe : v.compareSafe v1) :
    (l ↦ some v) ⊢ WP hl(cmpXchg(v(#l), v(&v1), v(&v2))) @ s ; E [{ _r, ∃ w, l ↦ some w }] := by
  iintro Hpt
  wp_cmpxchg with Heq Hne
  · imodintro
    iexists v2
    iexact Hpt
  · imodintro
    iexists v
    iexact Hpt

example {l : Loc} {v : Val} :
    (l ↦ some v) ∗ Φ hl_val(#()) ⊢ WP hl(free(#l)) @ s ; E [{ Φ }] := by
  iintro ⟨Hpt, HΦ⟩
  wp_free
  imodintro
  iexact HΦ

example {v : Val} :
    ⊢ WP hl(ref(&v)) @ s ; E [{ w, ∃ l : Loc, ⌜w = hl_val(#l)⌝ ∗ l ↦ some v }] := by
  wp_alloc l with Hl
  imodintro
  iexists l
  iframe
  itrivial

example {v : Val} :
    ⊢ WP hl(allocn(#3, &v)) @ s ; E
      [{ w, ∃ l : Loc, ⌜w = hl_val(#l)⌝ ∗
          (l ↦∗ List.replicate (3 : Int).toNat v : IProp GF) }] := by
  wp_alloc l with Hl
  imodintro
  iexists l
  iframe
  itrivial

end heap

section apply

example {l : Loc} {v : Val} : ⊢@{IProp GF}
    l ↦ some v -∗ WP hl(!v(#l)) @ s ; E [{ w, ⌜w = v⌝ }] := by
  iintro Hpt
  wp_apply twp_load $$ Hpt
  iintro Hpt
  itrivial

-- under an evaluation context, after pure steps
example {l : Loc} : ⊢@{IProp GF}
    l ↦ some hl_val(#1) -∗ WP hl((#0 + #1) + !v(#l)) @ s ; E [{ w, ⌜w = hl_val(#2)⌝ }] := by
  iintro Hpt
  wp_smart_apply twp_load $$ Hpt
  iintro Hpt
  wp_pures
  imodintro
  itrivial

end apply

end Iris.HeapLang
