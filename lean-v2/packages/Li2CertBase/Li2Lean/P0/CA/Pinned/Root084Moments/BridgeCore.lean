/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Definitions

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem tableOK_zero (T : List QI) (f : ℕ → QI) :
    tableOK T f 0 = true := by rfl

theorem tableOK_succ (T : List QI) (f : ℕ → QI) (n : ℕ) :
    tableOK T f (n + 1) =
      (tableOK T f n && QI.subset (f n) (T.getD n ⟨0, 0⟩)) := by
  simp only [tableOK, List.range_succ, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true]

theorem tableOK_step (T : List QI) (f : ℕ → QI) (n : ℕ)
    (h : tableOK T f n = true)
    (hs : QI.subset (f n) (T.getD n ⟨0, 0⟩) = true) :
    tableOK T f (n + 1) = true := by
  rw [tableOK_succ, h, hs, Bool.and_true]

end Li2Lean.P0.CA.Pinned.Root084Moments

end
