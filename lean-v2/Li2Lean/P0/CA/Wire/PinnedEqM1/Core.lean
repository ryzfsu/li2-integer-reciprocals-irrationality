/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.Kit.ReceiptChain

@[expose] public section
namespace Li2Lean.P0.CA.Wire.PinnedEqM1
universe u

/-- Split a list structurally, without evaluating its elements. -/
theorem split_at {α : Type u} (n : Nat) (xs : List α) :
    xs = xs.take n ++ xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons x) (ih xs)

/-- Reassemble two checked halves using list structure only. -/
theorem join_halves {α : Type u} (xs a b c d e f g h : List α)
    (left : xs.take 1024 = a ++ b ++ c ++ d)
    (right : xs.drop 1024 = e ++ f ++ g ++ h) :
    xs = a ++ b ++ c ++ d ++ e ++ f ++ g ++ h := by
  calc
    xs = xs.take 1024 ++ xs.drop 1024 := split_at 1024 xs
    _ = (a ++ b ++ c ++ d) ++ (e ++ f ++ g ++ h) :=
      (congrArg (fun ys => ys ++ xs.drop 1024) left).trans
        (congrArg (fun ys => (a ++ b ++ c ++ d) ++ ys) right)
    _ = _ := by simp only [List.append_assoc]

theorem congr_four {α : Type u} {a b c d e f g h : List α}
    (h0 : a = e) (h1 : b = f) (h2 : c = g) (h3 : d = h) :
    a ++ b ++ c ++ d = e ++ f ++ g ++ h := by
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

theorem flatten_four_eights {α : Type u}
    (c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : List α) :
    (c00 ++ c01 ++ c02 ++ c03 ++ c04 ++ c05 ++ c06 ++ c07) ++ (c08 ++ c09 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15) ++ (c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23) ++ (c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31) =
    c00 ++ c01 ++ c02 ++ c03 ++ c04 ++ c05 ++ c06 ++ c07 ++ c08 ++ c09 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 := by
  simp only [List.append_assoc]

end Li2Lean.P0.CA.Wire.PinnedEqM1
end
