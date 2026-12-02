/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Checker

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

namespace M6Rows075

def stateAfter : List RowI → ℤ → ℕ → List ℤ → ℤ × ℕ × List ℤ
  | [], ln, ld, vl => (ln, ld, vl)
  | r :: rs, _, _, _ => stateAfter rs r.2.2.1 r.2.2.2.1 (endVals r.2.2.1 r.2.2.2.1)

theorem chainCheck_append (xs ys : List RowI) (ln : ℤ) (ld : ℕ) (vl : List ℤ)
    (hx : chainCheck xs ln ld vl = true)
    (hy : chainCheck ys (stateAfter xs ln ld vl).1
      (stateAfter xs ln ld vl).2.1 (stateAfter xs ln ld vl).2.2 = true) :
    chainCheck (xs ++ ys) ln ld vl = true := by
  revert ln ld vl
  induction xs with
  | nil => intro ln ld vl hx hy; exact hy
  | cons r rs ih =>
      intro ln ld vl hx hy
      simp only [List.cons_append, chainCheck, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, ih r.2.2.1 r.2.2.2.1 (endVals r.2.2.1 r.2.2.2.1) hx.2 hy⟩

end M6Rows075

end Li2Lean.P0.CA.Frequency.Data
end
