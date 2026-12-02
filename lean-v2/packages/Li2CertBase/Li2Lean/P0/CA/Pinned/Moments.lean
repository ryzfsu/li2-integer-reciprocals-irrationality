/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos120
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment048
public import Li2Lean.P0.CA.Pinned.MomentsData
public import Li2Lean.P0.CA.Pinned.LogEval
public import Li2Lean.P0.ConfigFejerLog

@[expose] public section


/-!
# Certified enclosures of the 49 Fejer contour moments

`cos (π r / 64)` is enclosed for `r < 128` by the complex exponential Taylor
remainder (`Complex.exp_bound'`) evaluated on a rational interval containing
`π r / 64` (Mathlib's 20-digit bounds for `π`).  The literal tables below are
checked against these computed enclosures by `decide +kernel`; the moment
table is then checked against the exact weighted sums of `contourMoment`.
-/

namespace Li2Lean.P0.CA.Pinned

open Li2Lean.P0.ConfigContourReference
open Li2Lean.P0.ConfigFejerLog

/-! ## Cosine Taylor polynomial -/

theorem I_pow_re (m : ℕ) :
    (Complex.I ^ m).re = if m % 2 = 1 then 0 else (if m % 4 = 0 then 1 else -1) := by
  have hm : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : m % 2 = (m % 4) % 2 := by omega
  rw [hm, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, ← hm, h2]
  interval_cases h : m % 4 <;> simp [h, pow_succ]

theorem cos_taylor (x : ℝ) (N : ℕ) (hx : |x| / (N.succ : ℝ) ≤ 1 / 2) :
    |Real.cos x - hornerR (castL (cosCoeffs N)) x| ≤ |x| ^ N / N.factorial * 2 := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := N) (by
    simpa [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] using hx)
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by
    simp [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hb
  refine le_trans ?_ hb
  have hre : (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range N, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      Real.cos x - hornerR (castL (cosCoeffs N)) x := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.re_sum, cosCoeffs,
      hornerR_range]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, mul_div_assoc,
      Complex.re_ofReal_mul]
    rw [show (Complex.I ^ m / ((m.factorial : ℝ) : ℂ)) =
        (((m.factorial : ℝ))⁻¹ : ℝ) * Complex.I ^ m by push_cast; ring,
      Complex.re_ofReal_mul, I_pow_re]
    unfold cosCoef
    split_ifs <;> push_cast <;> ring
  rw [← hre]
  exact Complex.abs_re_le_norm _

/-! ## Rational enclosure of `cos (π r / 64)` -/

theorem pi_mem : (QI.mk piLo piHi).Contains Real.pi := by
  constructor
  · have := Real.pi_gt_d20; simp only [piLo]; push_cast; norm_num at this ⊢; linarith
  · have := Real.pi_lt_d20; simp only [piHi]; push_cast; norm_num at this ⊢; linarith

theorem hornerIR_sound (p : List ℚ) {T : QI} {t : ℝ} (ht : T.Contains t) :
    (hornerIR p T).Contains (hornerR (castL p) t) := by
  induction p with
  | nil => simpa [hornerIR, hornerR, castL] using QI.mem_pt (0 : ℚ)
  | cons a as ih =>
      simpa [hornerIR, hornerR, castL] using
        QI.mem_round (QI.mem_add (QI.mem_pt a) (QI.mem_mul ht ih))

/-- Enclosure on the first quadrant, `r ≤ 32`. -/
theorem cosBase_sound (r : ℕ) (hr : r ≤ 32) :
    (cosBase r).Contains (Real.cos (Real.pi * r / 64)) := by
  have hx : (cosArg r).Contains (Real.pi * r / 64) := by
    have h := pi_mem
    simp only [QI.Contains, cosArg] at h ⊢
    push_cast
    have hr0 : (0 : ℝ) ≤ r := by positivity
    constructor <;> nlinarith [h.1, h.2]
  have hpos : 0 ≤ Real.pi * r / 64 := by positivity
  have hrR : (r : ℝ) ≤ 32 := by exact_mod_cast hr
  have hhiv : ((cosArg r).hi : ℝ) ≤ 2 := by
    simp only [cosArg, piHi]; push_cast; nlinarith
  have hcond : |Real.pi * r / 64| / ((30 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    rw [abs_of_nonneg hpos]; push_cast; linarith [hx.2]
  have ht := cos_taylor (Real.pi * r / 64) 30 hcond
  have herr : |Real.pi * r / 64| ^ 30 / (Nat.factorial 30 : ℝ) * 2 ≤
      ((((cosArg r).hi ^ 30 / ((Nat.factorial 30 : ℕ) : ℚ) * 2 : ℚ)) : ℝ) := by
    rw [abs_of_nonneg hpos]; push_cast
    gcongr
    exact hx.2
  exact QI.mem_widen (hornerIR_sound (cosCoeffs 30) hx) (ht.trans herr)

theorem cosEnc_sound (r : ℕ) (hr : r < 128) :
    (cosEnc r).Contains (Real.cos (Real.pi * r / 64)) := by
  unfold cosEnc
  split_ifs with h1 h2 h3
  · exact cosBase_sound r h1
  · have h := QI.mem_neg (cosBase_sound (64 - r) (by omega))
    have e : Real.pi * ((64 - r : ℕ) : ℝ) / 64 = Real.pi - Real.pi * r / 64 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, Real.cos_pi_sub, neg_neg] at h
    exact h
  · have h := QI.mem_neg (cosBase_sound (r - 64) (by omega))
    have e : Real.pi * r / 64 = Real.pi * ((r - 64 : ℕ) : ℝ) / 64 + Real.pi := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, Real.cos_add_pi]
    exact h
  · have h := cosBase_sound (128 - r) (by omega)
    have e : Real.pi * ((128 - r : ℕ) : ℝ) / 64 = 2 * Real.pi - Real.pi * r / 64 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, Real.cos_two_pi_sub] at h
    exact h

/-! ## Literal tables -/

theorem tableOK_mem {T : List QI} {f : ℕ → QI} {n : ℕ} (h : tableOK T f n = true)
    {r : ℕ} (hr : r < n) {x : ℝ} (hx : (f r).Contains x) : (T.getD r ⟨0, 0⟩).Contains x := by
  unfold tableOK at h
  rw [List.all_eq_true] at h
  exact QI.mem_of_subset (h r (List.mem_range.mpr hr)) hx

theorem cosTable_ok : tableOK cosTable cosEnc 128 = true :=
  Li2Lean.P0.CA.Pinned.Root084Moments.cosPrefix128

theorem cosTable_mem (r : ℕ) (hr : r < 128) :
    (cosTable.getD r ⟨0, 0⟩).Contains (Real.cos (Real.pi * r / 64)) :=
  tableOK_mem cosTable_ok hr (cosEnc_sound r hr)

/-! ## Moments -/

theorem sumI_sound : ∀ {Is : List QI} {xs : List ℝ}, List.Forall₂ QI.Contains Is xs →
    (sumI Is).Contains xs.sum
  | [], [], List.Forall₂.nil => by simpa [sumI] using QI.mem_pt (0 : ℚ)
  | _ :: _, _ :: _, List.Forall₂.cons h hs => by
      simpa [sumI] using QI.mem_add h (sumI_sound hs)

theorem finset_sum_range_eq_list (n : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, a j = ((List.range n).map a).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
      List.sum_append]; simp

theorem sumI_range (n : ℕ) (I : ℕ → QI) (a : ℕ → ℝ) (h : ∀ j < n, (I j).Contains (a j)) :
    (sumI ((List.range n).map I)).Contains (∑ j ∈ Finset.range n, a j) := by
  rw [finset_sum_range_eq_list]
  apply sumI_sound
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem momentTable_ok : tableOK momentTable momentComp 49 = true :=
  Li2Lean.P0.CA.Pinned.Root084Moments.momentPrefix049

theorem cos_contourAngle (n j : ℕ) :
    Real.cos ((n : ℝ) * (Real.pi * (2 * (j : ℝ) + 1) / 64)) =
      Real.cos (Real.pi * (((n * (2 * j + 1)) % 128 : ℕ) : ℝ) / 64) := by
  have hdm := Nat.div_add_mod (n * (2 * j + 1)) 128
  have : (n : ℝ) * (Real.pi * (2 * (j : ℝ) + 1) / 64) =
      Real.pi * (((n * (2 * j + 1)) % 128 : ℕ) : ℝ) / 64 +
        (((n * (2 * j + 1)) / 128 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hc : ((n * (2 * j + 1) : ℕ) : ℝ) =
        128 * (((n * (2 * j + 1)) / 128 : ℕ) : ℝ) + (((n * (2 * j + 1)) % 128 : ℕ) : ℝ) := by
      exact_mod_cast hdm.symm
    push_cast at hc
    linear_combination (Real.pi / 64) * hc
  rw [this, Real.cos_add_nat_mul_two_pi]

theorem momentComp_sound (n : ℕ) : (momentComp n).Contains (contourMoment n) := by
  unfold momentComp contourMoment
  have hsum : (sumI ((List.range 64).map (fun j =>
      QI.smul (weightQ j) (cosTable.getD ((n * (2 * j + 1)) % 128) ⟨0, 0⟩)))).Contains
      (∑ j ∈ Finset.range 64, (weightQ j : ℝ) *
        Real.cos (Real.pi * (((n * (2 * j + 1)) % 128 : ℕ) : ℝ) / 64)) := by
    apply sumI_range
    intro j _
    exact QI.mem_smul _ (cosTable_mem _ (Nat.mod_lt _ (by norm_num)))
  have h := QI.mem_smul (1 - (n : ℚ) / 49) hsum
  convert h using 1
  push_cast
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [show contourAngle j = Real.pi * (2 * ((j : ℕ) : ℝ) + 1) / 64 from rfl, cos_contourAngle]
  congr 1
  simp [contourWeight, weightQ, Li2Lean.P0.ConfigData.referenceDenominator]

theorem moment_mem (n : ℕ) (hn : n < 49) :
    (momentTable.getD n ⟨0, 0⟩).Contains (contourMoment n) :=
  tableOK_mem momentTable_ok hn (momentComp_sound n)

end Li2Lean.P0.CA.Pinned

end
