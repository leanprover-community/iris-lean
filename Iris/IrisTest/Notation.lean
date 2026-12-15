/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Alex Keizer
-/
module

public import Iris.BI.BIBase
public import Iris.BI.Telescopes
public import Iris.BI.Updates

@[expose] public section

namespace IrisTest
open Iris BI

variable {SI : Type _} [SIdx SI]
local stepindex SI

/-! This file contains tests for the predefined separation logic notations. -/

variable (p : Bool) (φ : Prop)
variable [inst : BIBase PROP] (P Q R : PROP) (Ψ : Nat → PROP) (Φ : Nat → Nat → PROP)

/-! ## Interface -/

/-- info: P ⊢ Q : Prop -/
#guard_msgs in
#check P ⊢ Q

/-- info: iprop(emp) : ?m.2 -/
#guard_msgs in
#check iprop(emp)

/-- info: iprop(⌜φ⌝) : ?m.2 -/
#guard_msgs in
#check iprop(⌜φ⌝)

/-- info: iprop(P ∧ Q) : PROP -/
#guard_msgs in
#check iprop(P ∧ Q)
/-- info: iprop(P ∧ Q ∧ R) : PROP -/
#guard_msgs in
#check iprop(P ∧ (Q ∧ R))

/-- info: iprop(P ∨ Q) : PROP -/
#guard_msgs in
#check iprop(P ∨ Q)
/-- info: iprop(P ∨ Q ∨ R) : PROP -/
#guard_msgs in
#check iprop(P ∨ (Q ∨ R))

/-- info: iprop(P → Q) : PROP -/
#guard_msgs in
#check iprop(P → Q)
/-- info: iprop(P → Q → R) : PROP -/
#guard_msgs in
#check iprop(P → (Q → R))
/-- info: iprop(P ∧ Q → R) : PROP -/
#guard_msgs in
#check iprop((P ∧ Q) → R)
/-- info: iprop(P → Q ∧ R) : PROP -/
#guard_msgs in
#check iprop(P → (Q ∧ R))

/-- info: «forall» Ψ : PROP -/
#guard_msgs in
#check iprop(BIBase.forall Ψ)
/-- info: iprop(∀ x, Ψ x) : PROP -/
#guard_msgs in
#check iprop(∀ x, Ψ x)
/-- info: iprop(∀ x, Ψ x) : PROP -/
#guard_msgs in
#check iprop(∀ (x : Nat), Ψ x)
/-- info: iprop(∀ x y, Φ x y) : PROP -/
#guard_msgs in
#check iprop(∀ x y, Φ x y)
/-- info: iprop(∀ x y, Φ x y) : PROP -/
#guard_msgs in
#check iprop(∀ (x : Nat) (y : Nat), Φ x y)
/-- info: iprop(∀ x y, Φ x y) : PROP -/
#guard_msgs in
#check iprop(∀ (x y : Nat), Φ x y)

/-- info: «exists» Ψ : PROP -/
#guard_msgs in
#check iprop(BIBase.exists Ψ)
/-- info: iprop(∃ x, Ψ x) : PROP -/
#guard_msgs in
#check iprop(∃ x, Ψ x)
/-- info: iprop(∃ x, Ψ x) : PROP -/
#guard_msgs in
#check iprop(∃ (x : Nat), Ψ x)
/-- info: iprop(∃ x y, Φ x y) : PROP -/
#guard_msgs in
#check iprop(∃ x y, Φ x y)
/-- info: iprop(∃ x y, Φ x y) : PROP -/
#guard_msgs in
#check iprop(∃ (x : Nat) (y : Nat), Φ x y)
/-- info: iprop(∃ x y, Φ x y) : PROP -/
#guard_msgs in
#check iprop(∃ (x y : Nat), Φ x y)

/-- info: iprop(P ∗ Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ Q)
/-- info: iprop(P ∗ Q ∗ R) : PROP -/
#guard_msgs in
#check iprop(P ∗ (Q ∗ R))

section StdTelescopes
open Iris.Std

variable {TT : Tele} (P : TT.Arg → TT.Arg → TT.Arg → TT.Arg → Prop) (Q : TT.Arg → Prop)

/-- info: ∀.. x y, ∃.. a b, P x y a b : Prop -/
#guard_msgs in
#check ∀.. x, ∀.. y, ∃.. a, ∃.. b, P x y a b
/-- info: Tele.tforall Q : Prop -/
#guard_msgs in
#check (Std.Tele.tforall Q)
/-- info: Tele.texist Q : Prop -/
#guard_msgs in
#check (Std.Tele.texist Q)

end StdTelescopes

section BITelescopes
open Iris.Std

variable [BI PROP] {TT : Tele} (Ψt : TT.Arg → PROP) (Φt : TT.Arg → TT.Arg → PROP)

/-- info: iprop(∀.. x, Ψt x) : PROP -/
#guard_msgs in
#check iprop(∀.. x, Ψt x)
/-- info: iprop(∀.. x y, Φt x y) : PROP -/
#guard_msgs in
#check iprop(∀.. x y, Φt x y)
/-- info: iprop(∃.. x, Ψt x) : PROP -/
#guard_msgs in
#check iprop(∃.. x, Ψt x)
/-- info: iprop(∃.. x y, Φt x y) : PROP -/
#guard_msgs in
#check iprop(∃.. x y, Φt x y)
/-- info: iprop((∀.. x, Ψt x) ∗ ∃.. y, Ψt y) : PROP -/
#guard_msgs in
#check iprop((∀.. x, Ψt x) ∗ ∃.. y, Ψt y)

end BITelescopes

/-- info: iprop(P -∗ Q) : PROP -/
#guard_msgs in
#check iprop(P -∗ Q)
/-- info: iprop(P -∗ Q -∗ R) : PROP -/
#guard_msgs in
#check iprop(P -∗ (Q -∗ R))
/-- info: iprop(P ∗ Q -∗ R) : PROP -/
#guard_msgs in
#check iprop((P ∗ Q) -∗ R)
/-- info: iprop(P -∗ Q ∗ R) : PROP -/
#guard_msgs in
#check iprop(P -∗ (Q ∗ R))

/-- info: iprop(<pers> P) : PROP -/
#guard_msgs in
#check iprop(<pers> P)
/-- info: iprop(<pers> P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((<pers> P) ∧ Q)
/-- info: iprop(P ∗ <pers> Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (<pers> Q))

/-- info: iprop(True) : ?m.2 -/
#guard_msgs in
#check iprop(True)
/-- info: iprop(False) : ?m.2 -/
#guard_msgs in
#check iprop(False)

/-- info: iprop(¬P) : PROP -/
#guard_msgs in
#check iprop(¬P)
/-- info: iprop(¬P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((¬P) ∧ Q)

/-! ## Term -/

/-- info: if true = true then Ψ 1 else iprop(False) : PROP -/
#guard_msgs in
#check iprop(if true then term(Ψ 1) else False)
/-- info: Ψ (1 + 1) : PROP -/
#guard_msgs in
#check iprop(Ψ (1 + 1))

/-- info: if p = true then iprop(□ P) else P : PROP -/
#guard_msgs in
#check iprop(if p then □ P else P)
/-- info: iprop((if p = true then □ P else P) ∗ Q) : PROP -/
#guard_msgs in
#check iprop((if p then □ P else P) ∗ Q)
/-- info: iprop(□ P) : PROP -/
#guard_msgs in
#check iprop((□ P : PROP))

/--
info: match p with
| true => Ψ 1
| false => iprop(False) : PROP
-/
#guard_msgs in
#check iprop(match p with
  | true => term(Ψ 1)
  | false => False)

/--
info: iprop(□
    match p with
    | true => Ψ 1
    | false => False) : PROP
-/
#guard_msgs in
#check iprop(□ match p with
  | true => term(Ψ 1)
  | false => False)

/--
info: match true with
| true => iprop(P ∗ Q)
| false => iprop(P ∗ Q) : PROP
-/
#guard_msgs in
#check iprop(match (generalizing := false) (motive := Bool → PROP) true with
  | true | false => P ∗ Q
)

/-! ## Derived Connectives -/

/-- info: ⊢ P : Prop -/
#guard_msgs in
#check ⊢ P
/-- info: P ⊣⊢ Q : Prop -/
#guard_msgs in
#check P ⊣⊢ Q

/-- info: iprop(P ↔ Q) : PROP -/
#guard_msgs in
#check iprop(P ↔ Q)
/-- info: iprop(P ∧ Q ↔ Q ∧ P) : PROP -/
#guard_msgs in
#check iprop((P ∧ Q) ↔ (Q ∧ P))

/-- info: iprop(P ∗-∗ Q) : PROP -/
#guard_msgs in
#check iprop(P ∗-∗ Q)
/-- info: iprop(P ∗ Q ∗-∗ Q ∗ P) : PROP -/
#guard_msgs in
#check iprop((P ∗ Q) ∗-∗ (Q ∗ P))

/-- info: iprop(<affine> P) : PROP -/
#guard_msgs in
#check iprop(<affine> P)
/-- info: iprop(<affine> P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((<affine> P) ∧ Q)
/-- info: iprop(P ∗ <affine> Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (<affine> Q))

/-- info: iprop(<absorb> P) : PROP -/
#guard_msgs in
#check iprop(<absorb> P)
/-- info: iprop(<absorb> P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((<absorb> P) ∧ Q)
/-- info: iprop(P ∗ <absorb> Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (<absorb> Q))

/-- info: iprop(□ P) : PROP -/
#guard_msgs in
#check iprop(□ P)
/-- info: iprop(□ P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((□ P) ∧ Q)
/-- info: iprop(P ∗ □ Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (□ Q))

/-- info: iprop(<pers>?p P) : PROP -/
#guard_msgs in
#check iprop(<pers>?p P)
/-- info: iprop(<pers>?p P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((<pers>?p P) ∧ Q)
/-- info: iprop(P ∗ <pers>?p Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (<pers>?p Q))

/-- info: iprop(<affine>?p P) : PROP -/
#guard_msgs in
#check iprop(<affine>?p P)
/-- info: iprop(<affine>?p P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((<affine>?p P) ∧ Q)
/-- info: iprop(P ∗ <affine>?p Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (<affine>?p Q))

/-- info: iprop(<absorb>?p P) : PROP -/
#guard_msgs in
#check iprop(<absorb>?p P)
/-- info: iprop(<absorb>?p P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((<absorb>?p P) ∧ Q)
/-- info: iprop(P ∗ <absorb>?p Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (<absorb>?p Q))

/-- info: iprop(□?p P) : PROP -/
#guard_msgs in
#check iprop(□?p P)
/-- info: iprop(□?p P ∧ Q) : PROP -/
#guard_msgs in
#check iprop((□?p P) ∧ Q)
/-- info: iprop(P ∗ □?p Q) : PROP -/
#guard_msgs in
#check iprop(P ∗ (□?p Q))

/-! ## Paren-less form -/

/-- info: iprop(P ∧ Q) : PROP -/
#guard_msgs in
#check iprop% P ∧ Q
/-- info: iprop(P ∗ Q) : PROP -/
#guard_msgs in
#check iprop% P ∗ Q
/-- info: iprop(∀ x, Ψ x) : PROP -/
#guard_msgs in
#check iprop% ∀ x, Ψ x

/-! ### Paren-less MWE

A fancy update over a `match` on a small inductive: one branch returns
`Φ r` directly, the other shifts masks before a recursive call. The body
is written with the paren-less `iprop`, which eats the entire RHS. -/

section MWE

variable [FUpd PROP]

inductive A (R : Type) where
  | a : R → A R
  | b : A R → A R

variable {R : Type} (E1 E2 : CoPset)

def f (g : A R → (R → PROP) → PROP) :
    A R → (R → PROP) → PROP := iprop%
  fun x Φ => |={E1}=>
    match x with
    | A.a r  => Φ r
    | A.b x' => iprop% |={E1,E2}=> g x' Φ

end MWE

section UpdateEntails
variable [BI PROP] [FUpd PROP] (E : CoPset) (P Q R : PROP)

/- Error message when the update modality encloses the entire entailment. -/
/-- info: Try this:
  [apply] (|={E}=> P ∗ Q) ⊢ R
---
error: Parsing error: the whole entailment is within the scope of the update modality.
  Write (|={E}=> P ∗ Q) ⊢ R instead of |={E}=> P ∗ Q ⊢ R. -/
#guard_msgs (whitespace := lax) in
#check |={E}=> P ∗ Q ⊢ R

/- Same test but with `⊢@{PROP}` instead of `⊢`. -/
/-- info: Try this:
  [apply] (|={E}=> P ∗ Q) ⊢@{PROP} R
---
error: Parsing error: the whole entailment is within the scope of the update modality.
  Write (|={E}=> P ∗ Q) ⊢@{PROP} R instead of |={E}=> P ∗ Q ⊢@{PROP} R. -/
#guard_msgs (whitespace := lax) in
#check |={E}=> P ∗ Q ⊢@{PROP} R

/- No parsing error when parentheses are used. -/
/-- info: (|={E}=> P ∗ Q) ⊢ R : Prop -/
#guard_msgs in
#check (|={E}=> P ∗ Q) ⊢ R

end UpdateEntails

end IrisTest
