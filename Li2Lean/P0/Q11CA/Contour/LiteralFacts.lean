/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

@[expose] public section

/-!
Generic closed-literal facts for the LiteralState certificates (round 28, Lean engineering only).

Each `have h : T := by decide +kernel` on closed integer literals created one auxiliary
`Decidable` theorem per distinct `T` and module. These lemmas let the generator close the same
`T` by a term: a single `Nat.beq`/`Eq.refl` evaluation for `≠ 0`, `rfl` for literal equalities,
and an offline-computed Nat gap for `≤`/`<`. Core Lean only; no Mathlib.
-/

namespace Li2Lean.P0.Q11CA.LitFacts

theorem intNe0 (n : Nat) (h : Nat.beq n 0 = false) : (OfNat.ofNat n : Int) ≠ 0 := by
  intro he
  have h0 : n = 0 := Int.ofNat.inj he
  subst h0
  exact Bool.noConfusion h

theorem natNe0 (n : Nat) (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro he
  subst he
  exact Bool.noConfusion h

theorem intLe (a b : Int) (k : Nat) (h : b - a = Int.ofNat k) : a ≤ b := by
  show Int.NonNeg (b - a); rw [h]; exact Int.NonNeg.mk k

theorem intLt (a b : Int) (k : Nat) (h : b - (a + 1) = Int.ofNat k) : a < b := by
  show Int.NonNeg (b - (a + 1)); rw [h]; exact Int.NonNeg.mk k

end Li2Lean.P0.Q11CA.LitFacts
