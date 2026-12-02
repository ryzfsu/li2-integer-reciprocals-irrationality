/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.Kit.ReceiptChain

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Frequency
open Li2Lean.F_L8

/-- Boolean exact-chain check (same recursion as `ExactChainSpec`). -/
def chainOK : List ReceiptCell → ℚ → ℚ → Bool
  | [], _, _ => false
  | [c], a, b => decide (c.lo = a) && decide (c.hi = b) && decide (c.lo ≤ c.hi)
  | c :: d :: rest, a, b =>
      decide (c.lo = a) && decide (c.hi = d.lo) && decide (c.lo ≤ c.hi) &&
        chainOK (d :: rest) d.lo b

theorem chainOK_spec : ∀ (l : List ReceiptCell) (a b : ℚ),
    chainOK l a b = true → ExactChainSpec l a b
  | [], _, _, h => by simp [chainOK] at h
  | [c], a, b, h => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
  | c :: d :: rest, a, b, h => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, chainOK_spec (d :: rest) d.lo b h.2⟩

theorem rowsSplit_chainOK_of_exactChain {l : List ReceiptCell} {a b : ℚ}
    (h : ExactChain l a b) : chainOK l a b = true := by
  induction h with
  | one c a b hleft hright hwidth =>
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hleft, hright⟩, hwidth⟩
  | more c d rest a b hleft hadj hwidth htail ih =>
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hleft, hadj⟩, hwidth⟩, ih⟩

theorem rowsSplit_chain_widths {l : List ReceiptCell} {a b : ℚ}
    (h : ExactChain l a b) : ∀ c ∈ l, c.lo ≤ c.hi := by
  induction h with
  | one c a b hleft hright hwidth =>
      intro x hx
      have hxc : x = c := List.mem_singleton.mp hx
      subst x
      exact hwidth
  | more c d rest a b hleft hadj hwidth htail ih =>
      intro x hx
      rcases List.mem_cons.mp hx with hxc | hx
      · subst x; exact hwidth
      · exact ih x hx

theorem rowsSplit_length_append {xs ys : List ReceiptCell} {n m : Nat}
    (hx : xs.length = n) (hy : ys.length = m) : (xs ++ ys).length = n + m := by
  rw [List.length_append, hx, hy]

theorem rowsSplit_all_append {xs ys : List ReceiptCell} {p : ReceiptCell → Bool}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy]
  rfl

end Li2Lean.P0.CA.Frequency
end
