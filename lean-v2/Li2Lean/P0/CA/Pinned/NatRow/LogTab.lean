/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.NatRow.Defs

/-! The shared logarithm table of `NatRow` lies outside the existing enclosure `logI`. -/

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.NatRow

open Li2Lean.P0.CA.Pinned

def logTabCheck : Bool :=
  (List.range 256).all fun i =>
    decide (-((negLo (i + 1) : ℚ)) / (scaleS : ℚ) ≤ (logI (((i + 1 : ℕ) : ℚ) / 8192)).lo ∧
      (logI (((i + 1 : ℕ) : ℚ) / 8192)).hi ≤ -((negHi (i + 1) : ℚ)) / (scaleS : ℚ))

theorem logTabCheck_ok : logTabCheck = true := by decide +kernel

theorem log_bounds {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 256) :
    -((negLo n : ℝ)) / (scaleS : ℝ) ≤ Real.log ((n : ℝ) / 8192) ∧
      Real.log ((n : ℝ) / 8192) ≤ -((negHi n : ℝ)) / (scaleS : ℝ) := by
  have h := logTabCheck_ok
  unfold logTabCheck at h
  rw [List.all_eq_true] at h
  have hmem : n - 1 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have hn := h (n - 1) hmem
  rw [show n - 1 + 1 = n by omega] at hn
  simp only [decide_eq_true_eq] at hn
  obtain ⟨hlo, hhi⟩ := hn
  have hq : (0 : ℚ) < (n : ℚ) / 8192 :=
    div_pos (by exact_mod_cast (by omega : 0 < n)) (by norm_num)
  obtain ⟨s1, s2⟩ := logI_sound hq
  have c1 : ((-((negLo n : ℚ)) / (scaleS : ℚ) : ℚ) : ℝ) ≤ ((logI ((n : ℚ) / 8192)).lo : ℝ) := by
    exact_mod_cast hlo
  have c2 : ((logI ((n : ℚ) / 8192)).hi : ℝ) ≤ ((-((negHi n : ℚ)) / (scaleS : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hhi
  push_cast at c1 c2 s1 s2
  exact ⟨c1.trans s1, s2.trans c2⟩

end Li2Lean.P0.CA.Pinned.NatRow
end
