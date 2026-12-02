/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Data
public import Li2Lean.P0.Q11FrequencyRowCheck

@[expose] public section
namespace Li2Lean.P0.Q11Data.TailSplit093
open Li2Lean.F_L8 Li2Lean.P0.CA.Receipt

theorem all_take_drop093 (cells : List ReceiptCell) (n : ℕ) :
    cells.all q11CellCheckZ =
      ((cells.take n).all q11CellCheckZ && (cells.drop n).all q11CellCheckZ) := by
  rw [← List.all_append, List.take_append_drop]

universe u

theorem all_drop_splice093 {α : Type u} (xs : List α) (f : α → Bool) (k w : Nat)
    (h : ((xs.drop k).take w).all f = true)
    (t : (xs.drop (k + w)).all f = true) : (xs.drop k).all f = true := by
  have hdrop : (xs.drop k).drop w = xs.drop (k + w) := by
    simp only [List.drop_drop]
  have happ : (xs.drop k).take w ++ xs.drop (k + w) = xs.drop k := by
    rw [← hdrop, List.take_append_drop]
  have ha := congrArg (fun ys : List α => ys.all f) happ
  rw [List.all_append, h, t] at ha
  exact ha.symm


end Li2Lean.P0.Q11Data.TailSplit093
end
