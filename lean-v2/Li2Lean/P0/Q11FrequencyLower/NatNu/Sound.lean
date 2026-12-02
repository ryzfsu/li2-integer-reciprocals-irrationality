/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Coeff
public import Li2Lean.P0.Q11FrequencyPenaltyRowsAgy

/-!
# Soundness of the Nat-only weighted q11 row check

`nu_sound` bounds the exterior contour potential from above by the natural number data,
through the v13 exterior Fourier formula `q11ExteriorContourPotential_neg`, the coefficient
enclosures `q11CoeffI_mem` (one table decision `coeffCheck_ok`) and `logMantGe_sound`.
`rowLower_le_of_nu` is `q11RowLowerRealWeightedTight_le` with the contour bound as a
hypothesis.  `chainSix_sound` yields `Q11FrequencyCellsLower` for six chained rows.
-/

@[expose] public section
namespace Li2Lean.P0.Q11Data.NatNu

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.ConfigContourReference
open Li2Lean.P0.ConfigContourKernel
open Li2Lean.P0.ConfigContourFormula
open Li2Lean.P0.ConfigContourTail
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ActualReferenceQLogOutsideCheck

/-! ## Coefficient table -/

theorem kappa_le {n : ℕ} (hn : n < 49) :
    ((kappaQOf packedCoefficients n : ℚ) : ℝ) ≤
      (-1 : ℝ) ^ n * ((1 + contourRatio ^ n) * q11ExteriorContourMoment n / (n : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := q11CoeffI_mem hn
  have hok : coeffOK n = true := by
    have h := coeffCheck_ok
    unfold coeffCheck at h
    rw [List.all_eq_true] at h
    exact h n (List.mem_range.mpr hn)
  unfold coeffOK at hok
  rw [decide_eq_true_eq] at hok
  rcases Nat.even_or_odd n with he | ho
  · have h2 : n % 2 = 0 := Nat.even_iff.mp he
    rw [if_pos h2] at hok
    rw [he.neg_one_pow, one_mul]
    have hc : ((kappaQOf packedCoefficients n : ℚ) : ℝ) ≤ ((q11CoeffI n).lo : ℝ) := by
      exact_mod_cast hok
    exact hc.trans hlo
  · have h2 : ¬ n % 2 = 0 := by
      rw [Nat.odd_iff] at ho
      omega
    rw [if_neg h2] at hok
    rw [ho.neg_one_pow, neg_one_mul]
    have hc : ((kappaQOf packedCoefficients n : ℚ) : ℝ) ≤ -((q11CoeffI n).hi : ℝ) := by
      exact_mod_cast hok
    linarith

/-! ## Power recurrence and signed sums -/

theorem powerScale_pos : (0 : ℝ) < (powerScale : ℝ) := by norm_num [powerScale]

theorem ceil_power_eq (x : ℕ) :
    (x + 18446744073709551615) / powerScale = cdiv x powerScale := by
  have h : x + 18446744073709551616 - 1 = x + 18446744073709551615 := by omega
  unfold cdiv powerScale
  rw [h]

theorem sums_succ (packed uLo uHi fuel index a b pos neg : ℕ) :
    sums packed uLo uHi (fuel + 1) index a b pos neg =
      sums packed uLo uHi fuel (index + 1) (a * uLo / powerScale)
        ((b * uHi + 18446744073709551615) / powerScale)
        (cond (coefficient packed index).1 pos (pos + (coefficient packed index).2 * a))
        (cond (coefficient packed index).1 (neg + (coefficient packed index).2 * b) neg) := by
  rfl

theorem term_step (ng : Bool) (m a b pos neg : ℕ) (w K : ℝ)
    (haK : (a : ℝ) ≤ K * w) (hbK : K * w ≤ (b : ℝ)) :
    (((cond ng pos (pos + m * a) : ℕ) : ℝ) - ((cond ng (neg + m * b) neg : ℕ) : ℝ)) -
        ((pos : ℝ) - (neg : ℝ)) ≤
      1099511627776 * K *
        (((cond ng (-((m : ℕ) : ℚ)) ((m : ℕ) : ℚ) / 1099511627776 : ℚ) : ℝ) * w) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases ng
  · simp only [Bool.cond_false]
    push_cast
    linear_combination mul_le_mul_of_nonneg_left haK hm
  · simp only [Bool.cond_true]
    push_cast
    linear_combination mul_le_mul_of_nonneg_left hbK hm

theorem sums_spec (packed uLo uHi : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hlo : (uLo : ℝ) / powerScale ≤ u) (hhi : u ≤ (uHi : ℝ) / powerScale) :
    ∀ (fuel index a b pos neg : ℕ),
      (a : ℝ) / powerScale ≤ u ^ index → u ^ index ≤ (b : ℝ) / powerScale →
      (((sums packed uLo uHi fuel index a b pos neg).1 : ℝ) -
          ((sums packed uLo uHi fuel index a b pos neg).2 : ℝ)) - ((pos : ℝ) - (neg : ℝ)) ≤
        1099511627776 * (powerScale : ℝ) *
          ∑ j ∈ Finset.range fuel,
            ((kappaQOf packed (index + j) : ℚ) : ℝ) * u ^ (index + j) := by
  have hK := powerScale_pos
  intro fuel
  induction fuel with
  | zero =>
      intro index a b pos neg _ _
      simp [sums]
  | succ fuel ih =>
      intro index a b pos neg ha hb
      rw [sums_succ]
      have huLo : (0 : ℝ) ≤ (uLo : ℝ) / powerScale := by positivity
      have hui : 0 ≤ u ^ index := pow_nonneg hu index
      have ha' : (((a * uLo / powerScale : ℕ) : ℝ)) / powerScale ≤ u ^ (index + 1) := by
        have h1 : (((a * uLo / powerScale : ℕ) : ℝ)) ≤ ((a * uLo : ℕ) : ℝ) / powerScale :=
          natDiv_le _ _
        have h2 : (((a * uLo / powerScale : ℕ) : ℝ)) / powerScale ≤
            ((a * uLo : ℕ) : ℝ) / powerScale / powerScale := by gcongr
        have h3 : ((a * uLo : ℕ) : ℝ) / powerScale / powerScale =
            ((a : ℝ) / powerScale) * ((uLo : ℝ) / powerScale) := by
          push_cast
          ring
        have h4 : ((a : ℝ) / powerScale) * ((uLo : ℝ) / powerScale) ≤ u ^ index * u :=
          mul_le_mul ha hlo huLo hui
        rw [pow_succ]
        linarith
      have hb' : u ^ (index + 1) ≤
          (((b * uHi + 18446744073709551615) / powerScale : ℕ) : ℝ) / powerScale := by
        have h1 : ((b * uHi : ℕ) : ℝ) / powerScale ≤
            (((b * uHi + 18446744073709551615) / powerScale : ℕ) : ℝ) := by
          rw [ceil_power_eq]
          exact le_cdiv (by norm_num [powerScale])
        have h2 : ((b * uHi : ℕ) : ℝ) / powerScale / powerScale ≤
            (((b * uHi + 18446744073709551615) / powerScale : ℕ) : ℝ) / powerScale := by
          gcongr
        have h3 : ((b * uHi : ℕ) : ℝ) / powerScale / powerScale =
            ((b : ℝ) / powerScale) * ((uHi : ℝ) / powerScale) := by
          push_cast
          ring
        have h4 : u ^ index * u ≤ ((b : ℝ) / powerScale) * ((uHi : ℝ) / powerScale) :=
          mul_le_mul hb hhi hu (le_trans hui hb)
        rw [pow_succ]
        linarith
      have hrest := ih (index + 1) (a * uLo / powerScale)
        ((b * uHi + 18446744073709551615) / powerScale)
        (cond (coefficient packed index).1 pos (pos + (coefficient packed index).2 * a))
        (cond (coefficient packed index).1 (neg + (coefficient packed index).2 * b) neg) ha' hb'
      have hsum : ∑ j ∈ Finset.range (fuel + 1),
            ((kappaQOf packed (index + j) : ℚ) : ℝ) * u ^ (index + j) =
          ∑ j ∈ Finset.range fuel,
            ((kappaQOf packed (index + 1 + j) : ℚ) : ℝ) * u ^ (index + 1 + j) +
          ((kappaQOf packed index : ℚ) : ℝ) * u ^ index := by
        rw [Finset.sum_range_succ']
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have e : index + (j + 1) = index + 1 + j := by omega
        rw [e]
      rw [hsum, mul_add]
      have haK : (a : ℝ) ≤ powerScale * u ^ index := by
        rw [div_le_iff₀ hK] at ha
        linarith
      have hbK : powerScale * u ^ index ≤ (b : ℝ) := by
        rw [le_div_iff₀ hK] at hb
        linarith
      have hterm := term_step (coefficient packed index).1 (coefficient packed index).2 a b pos neg
        (u ^ index) (powerScale : ℝ) haK hbK
      have hk : kappaQOf packed index = cond (coefficient packed index).1
          (-((coefficient packed index).2 : ℚ)) ((coefficient packed index).2 : ℚ) / 1099511627776 :=
        rfl
      rw [← hk] at hterm
      linarith

/-! ## Contour potential bound -/

theorem q11ContourMassQ_cast : (q11ContourMassQ : ℝ) = q11ContourMass := by
  unfold q11ContourMassQ q11ContourMass
  rw [contour_pair_mass_sum]
  norm_num [denominator]

theorem nu_sound {r : Row} (hg : guardN r = true) :
    (1 / 2 : ℝ) ≤ (r.hn : ℝ) / r.hd ∧
    q11ContourPotential (-(((r.hn : ℝ) / r.hd : ℝ) : ℂ)) ≤
      (q11ContourMassQ : ℝ) * (lHiN r : ℝ) / twoE -
        (((sumsN packedCoefficients r).1 : ℝ) - ((sumsN packedCoefficients r).2 : ℝ)) /
          (1099511627776 * (powerScale : ℝ)) := by
  simp only [guardN, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hg
  have hK := powerScale_pos
  have hd0 : (0 : ℝ) < r.hd := by exact_mod_cast h1
  have hdne : (r.hd : ℝ) ≠ 0 := hd0.ne'
  have h2' : r.hd ≤ 2 * r.hn := h2
  have h2R : (r.hd : ℝ) ≤ 2 * r.hn := by exact_mod_cast h2'
  have ht : (1 / 2 : ℝ) ≤ (r.hn : ℝ) / r.hd := by
    rw [le_div_iff₀ hd0]
    linarith
  refine ⟨ht, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10000 * (r.hn : ℝ) + 11281 * (r.hd : ℝ) := ⟨_, rfl⟩
  have hxN : ((xN r : ℕ) : ℝ) = X := by
    rw [hX]
    simp only [xN, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hdelta : ((deltaN r : ℕ) : ℝ) = 32302589 * (r.hd : ℝ) ^ 2 := by
    simp only [deltaN, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h3' : deltaN r < xN r * xN r := h3
  have h3R : 32302589 * (r.hd : ℝ) ^ 2 < X ^ 2 := by
    have h : ((deltaN r : ℕ) : ℝ) < ((xN r : ℕ) : ℝ) * ((xN r : ℕ) : ℝ) := by exact_mod_cast h3'
    rw [hdelta, hxN] at h
    rw [sq X]
    exact h
  obtain ⟨Mr, hMr⟩ : ∃ Mr : ℝ, Mr = X ^ 2 - 32302589 * (r.hd : ℝ) ^ 2 := ⟨_, rfl⟩
  have hscaled : ((scaledN r : ℕ) : ℝ) = Mr * (18446744073709551616 : ℝ) ^ 2 := by
    have hle : deltaN r ≤ xN r * xN r := le_of_lt h3'
    simp only [scaledN, Nat.mul_eq, Nat.sub_eq]
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, hxN, hdelta, hMr]
    push_cast
    ring
  have h4' : r.sqrt * r.sqrt ≤ scaledN r := h4
  have h4R : (r.sqrt : ℝ) * r.sqrt ≤ Mr * (18446744073709551616 : ℝ) ^ 2 := by
    have h : ((r.sqrt * r.sqrt : ℕ) : ℝ) ≤ ((scaledN r : ℕ) : ℝ) := by exact_mod_cast h4'
    rw [Nat.cast_mul, hscaled] at h
    exact h
  have h5' : scaledN r < (r.sqrt + 1) * (r.sqrt + 1) := h5
  have h5R : Mr * (18446744073709551616 : ℝ) ^ 2 < ((r.sqrt : ℝ) + 1) * ((r.sqrt : ℝ) + 1) := by
    have h : ((scaledN r : ℕ) : ℝ) < (((r.sqrt + 1) * (r.sqrt + 1) : ℕ) : ℝ) := by
      exact_mod_cast h5'
    push_cast at h
    rw [hscaled] at h
    exact h
  -- discriminant and square root
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = ((r.hn : ℝ) / r.hd + 11281 / 10000) ^ 2 - 4 * contourScale ^ 2 * contourRatio :=
    ⟨_, rfl⟩
  have hDeq : D = Mr / (10000 * (r.hd : ℝ)) ^ 2 := by
    rw [hD, hMr, hX]
    unfold contourScale contourRatio
    field_simp <;> ring
  have hS0 : (0 : ℝ) ≤ r.sqrt := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 18446744073709551616 * 10000 * (r.hd : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos (by norm_num) hd0
  have hq0 : (0 : ℝ) < (10000 * (r.hd : ℝ)) ^ 2 := pow_pos (mul_pos (by norm_num) hd0) 2
  have hsq_lo : ((r.sqrt : ℝ) / c) ^ 2 ≤ D := by
    rw [hDeq, div_pow, div_le_div_iff₀ (pow_pos hc0 2) hq0]
    calc (r.sqrt : ℝ) ^ 2 * (10000 * (r.hd : ℝ)) ^ 2
        = ((r.sqrt : ℝ) * r.sqrt) * (10000 * (r.hd : ℝ)) ^ 2 := by ring
      _ ≤ (Mr * (18446744073709551616 : ℝ) ^ 2) * (10000 * (r.hd : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h4R (sq_nonneg _)
      _ = Mr * c ^ 2 := by rw [hc]; ring
  have hsq_hi : D ≤ (((r.sqrt : ℝ) + 1) / c) ^ 2 := by
    rw [hDeq, div_pow, div_le_div_iff₀ hq0 (pow_pos hc0 2)]
    calc Mr * c ^ 2 = (Mr * (18446744073709551616 : ℝ) ^ 2) * (10000 * (r.hd : ℝ)) ^ 2 := by
          rw [hc]; ring
      _ ≤ (((r.sqrt : ℝ) + 1) * ((r.sqrt : ℝ) + 1)) * (10000 * (r.hd : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h5R.le (sq_nonneg _)
      _ = ((r.sqrt : ℝ) + 1) ^ 2 * (10000 * (r.hd : ℝ)) ^ 2 := by ring
  have hsl : (r.sqrt : ℝ) / c ≤ Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hsq_lo
    rwa [Real.sqrt_sq (div_nonneg hS0 hc0.le)] at h
  have hsh : Real.sqrt D ≤ ((r.sqrt : ℝ) + 1) / c := by
    have h := Real.sqrt_le_sqrt hsq_hi
    rwa [Real.sqrt_sq (div_nonneg (by linarith) hc0.le)] at h
  -- radius bracket
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = outsideRadius ((r.hn : ℝ) / r.hd) := ⟨_, rfl⟩
  have hReq : R = ((r.hn : ℝ) / r.hd + 11281 / 10000 + Real.sqrt D) / 2 := by
    rw [hR, hD]
    rfl
  have hrLo : ((rLoN r : ℕ) : ℝ) = X * 18446744073709551616 + r.sqrt := by
    rw [← hxN]
    simp only [rLoN, sqrtScale, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hrDen : ((rDenN r : ℕ) : ℝ) = 20000 * (r.hd : ℝ) * 18446744073709551616 := by
    simp only [rDenN, sqrtScale, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
  have hden0 : (0 : ℝ) < ((rDenN r : ℕ) : ℝ) := by
    rw [hrDen]; exact mul_pos (mul_pos (by norm_num) hd0) (by norm_num)
  have hRlo : ((rLoN r : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ) ≤ R := by
    have e : ((rLoN r : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ) =
        ((r.hn : ℝ) / r.hd + 11281 / 10000 + (r.sqrt : ℝ) / c) / 2 := by
      rw [hrLo, hrDen, hc, hX]
      field_simp <;> ring
    rw [e, hReq]
    linarith
  have hRhi : R ≤ ((Nat.succ (rLoN r) : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ) := by
    have e : ((Nat.succ (rLoN r) : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ) =
        ((r.hn : ℝ) / r.hd + 11281 / 10000 + ((r.sqrt : ℝ) + 1) / c) / 2 := by
      rw [Nat.cast_succ, hrLo, hrDen, hc, hX]
      field_simp <;> ring
    rw [e, hReq]
    linarith
  have h6' : 0 < rLoN r := h6
  have hrLo0 : (0 : ℝ) < ((rLoN r : ℕ) : ℝ) := by exact_mod_cast h6'
  have hR0 : 0 < R := lt_of_lt_of_le (div_pos hrLo0 hden0) hRlo
  -- logarithm
  have hlog : Real.log R ≤ (lHiN r : ℝ) / twoE := by
    have h7' : rDenN r ≤ Nat.succ (rLoN r) := h7
    have hden : 0 < rDenN r := by exact_mod_cast hden0
    have hl := (logMantGe_sound hden h7').2
    exact (Real.log_le_log hR0 hRhi).trans hl
  -- parameter bracket
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = contourScale / R := ⟨_, rfl⟩
  have hcs : contourScale = 24233 / 20000 := rfl
  have hu0 : 0 ≤ u := by
    rw [hu, hcs]
    exact div_nonneg (by norm_num) hR0.le
  have hpar : outsideParameter ((r.hn : ℝ) / r.hd) = -u := by
    unfold outsideParameter
    rw [hu, ← hR]
    ring
  have hg0 : ((gN r : ℕ) : ℝ) =
      24233 * (r.hd : ℝ) * 18446744073709551616 * 18446744073709551616 := by
    simp only [gN, sqrtScale, powerScale, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hKv : (powerScale : ℝ) = 18446744073709551616 := by norm_num [powerScale]
  have hsucc0 : (0 : ℝ) < ((Nat.succ (rLoN r) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsuccne : ((Nat.succ (rLoN r) : ℕ) : ℝ) ≠ 0 := hsucc0.ne'
  have hrLone : ((rLoN r : ℕ) : ℝ) ≠ 0 := hrLo0.ne'
  have hulo : ((uLoN r : ℕ) : ℝ) / powerScale ≤ u := by
    have h1' : ((uLoN r : ℕ) : ℝ) ≤ ((gN r : ℕ) : ℝ) / ((Nat.succ (rLoN r) : ℕ) : ℝ) := by
      have e : uLoN r = gN r / Nat.succ (rLoN r) := rfl
      rw [e]
      exact natDiv_le _ _
    have h2' : contourScale / (((Nat.succ (rLoN r) : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ)) ≤ u := by
      rw [hu]
      exact div_le_div_of_nonneg_left (by rw [hcs]; norm_num) hR0 hRhi
    have e : contourScale / (((Nat.succ (rLoN r) : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ)) =
        ((gN r : ℕ) : ℝ) / ((Nat.succ (rLoN r) : ℕ) : ℝ) / powerScale := by
      rw [hg0, hrDen, hcs, hKv]
      field_simp <;> ring
    rw [e] at h2'
    have h3' : ((uLoN r : ℕ) : ℝ) / powerScale ≤
        ((gN r : ℕ) : ℝ) / ((Nat.succ (rLoN r) : ℕ) : ℝ) / powerScale := by gcongr
    linarith
  have huhi : u ≤ ((uHiN r : ℕ) : ℝ) / powerScale := by
    have hcd : uHiN r = cdiv (gN r) (rLoN r) := by
      show (gN r + (rLoN r - 1)) / rLoN r = cdiv (gN r) (rLoN r)
      unfold cdiv
      congr 1
      omega
    have h1' : ((gN r : ℕ) : ℝ) / ((rLoN r : ℕ) : ℝ) ≤ ((uHiN r : ℕ) : ℝ) := by
      rw [hcd]
      exact le_cdiv h6'
    have h2' : u ≤ contourScale / (((rLoN r : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ)) := by
      rw [hu]
      exact div_le_div_of_nonneg_left (by rw [hcs]; norm_num) (div_pos hrLo0 hden0) hRlo
    have e : contourScale / (((rLoN r : ℕ) : ℝ) / ((rDenN r : ℕ) : ℝ)) =
        ((gN r : ℕ) : ℝ) / ((rLoN r : ℕ) : ℝ) / powerScale := by
      rw [hg0, hrDen, hcs, hKv]
      field_simp <;> ring
    rw [e] at h2'
    have h3' : ((gN r : ℕ) : ℝ) / ((rLoN r : ℕ) : ℝ) / powerScale ≤
        ((uHiN r : ℕ) : ℝ) / powerScale := by gcongr
    linarith
  -- Fourier sum
  have hone : (powerScale : ℝ) / powerScale = 1 := div_self hK.ne'
  have hspec := sums_spec packedCoefficients (uLoN r) (uHiN r) u hu0 hulo huhi 49 0
    powerScale powerScale 0 0 (le_of_eq (by rw [pow_zero, hone])) (le_of_eq (by rw [pow_zero, hone]))
  have hsN : sumsN packedCoefficients r =
      sums packedCoefficients (uLoN r) (uHiN r) 49 0 powerScale powerScale 0 0 := rfl
  rw [← hsN] at hspec
  simp only [Nat.cast_zero, sub_zero, zero_add] at hspec
  have hkap : ∑ j ∈ Finset.range 49, ((kappaQOf packedCoefficients j : ℚ) : ℝ) * u ^ j ≤
      ∑ n ∈ Finset.range 49,
        ((1 + contourRatio ^ n) * q11ExteriorContourMoment n / (n : ℝ)) *
          outsideParameter ((r.hn : ℝ) / r.hd) ^ n := by
    apply Finset.sum_le_sum
    intro n hn49
    rw [hpar, neg_pow]
    have hk := kappa_le (Finset.mem_range.mp hn49)
    have hun : 0 ≤ u ^ n := pow_nonneg hu0 n
    calc ((kappaQOf packedCoefficients n : ℚ) : ℝ) * u ^ n ≤
        ((-1 : ℝ) ^ n * ((1 + contourRatio ^ n) * q11ExteriorContourMoment n / (n : ℝ))) *
          u ^ n := mul_le_mul_of_nonneg_right hk hun
      _ = ((1 + contourRatio ^ n) * q11ExteriorContourMoment n / (n : ℝ)) *
          ((-1) ^ n * u ^ n) := by ring
  have hcK : (0 : ℝ) ≤ 1099511627776 * (powerScale : ℝ) := by positivity
  have hmulk := mul_le_mul_of_nonneg_right hkap hcK
  have hfour : (((sumsN packedCoefficients r).1 : ℝ) - ((sumsN packedCoefficients r).2 : ℝ)) /
      (1099511627776 * (powerScale : ℝ)) ≤
      ∑ n ∈ Finset.range 49,
        ((1 + contourRatio ^ n) * q11ExteriorContourMoment n / (n : ℝ)) *
          outsideParameter ((r.hn : ℝ) / r.hd) ^ n := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hK)]
    linear_combination hspec + hmulk
  rw [q11ExteriorContourPotential_neg _ ht, ← hR, ← q11ContourMassQ_cast]
  have hmass0 : (0 : ℝ) ≤ q11ContourMassQ := by norm_num [q11ContourMassQ]
  have hml : (q11ContourMassQ : ℝ) * Real.log R ≤ (q11ContourMassQ : ℝ) * ((lHiN r : ℝ) / twoE) :=
    mul_le_mul_of_nonneg_left hlog hmass0
  linear_combination hml + hfour

/-! ## Floor comparison -/

theorem lowerCheck_nat {r : Row} {T : ℤ} {lHi pos neg : ℕ}
    (h : lowerCheck r T lHi pos neg = true) :
    ∃ Tp Tn : ℕ, (T : ℝ) = (Tp : ℝ) - (Tn : ℝ) ∧
      r.floorNum * (14855280471424563298789490688000000000000 * r.ld) +
        r.floorDen * (r.ld * ((12576088123310263498037339509672787312640 +
          lHi * 5810425938448054484992) + (neg * 732421875 + Tn * 12884901888000000000000))) <
      r.floorDen * (r.ln * 35621406806662891438832043044043227136000 +
        r.ld * (pos * 732421875 + Tp * 12884901888000000000000)) := by
  unfold lowerCheck at h
  cases T with
  | ofNat n =>
      refine ⟨n, 0, by simp, ?_⟩
      simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at h
      simpa using h
  | negSucc n =>
      refine ⟨0, n + 1, by simp [Int.cast_negSucc], ?_⟩
      simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one] at h
      simpa using h

theorem lowerCheck_sound {r : Row} {T : ℤ} {lHi pos neg : ℕ}
    (hld : 0 < r.ld) (hb : 0 < r.floorDen) (h : lowerCheck r T lHi pos neg = true) :
    (r.floorNum : ℝ) / r.floorDen ≤
      (T : ℝ) / twoE + (-1 / 2 - (l2hi : ℝ) / 2 +
        (r.ln : ℝ) / r.ld * (2397895272 / 1000000000 : ℝ) -
        ((q11ContourMassQ : ℝ) * (lHi : ℝ) / twoE -
          ((pos : ℝ) - (neg : ℝ)) / (1099511627776 * (powerScale : ℝ)))) := by
  have hbR : (0 : ℝ) < r.floorDen := by exact_mod_cast hb
  have hldR : (0 : ℝ) < r.ld := by exact_mod_cast hld
  have hbne : (r.floorDen : ℝ) ≠ 0 := hbR.ne'
  have hldne : (r.ld : ℝ) ≠ 0 := hldR.ne'
  obtain ⟨Tp, Tn, hT, hcheck⟩ := lowerCheck_nat h
  have hR : ((r.floorNum : ℝ) * (14855280471424563298789490688000000000000 * r.ld) +
        r.floorDen * (r.ld * ((12576088123310263498037339509672787312640 +
          lHi * 5810425938448054484992) + (neg * 732421875 + Tn * 12884901888000000000000)))) <
      r.floorDen * (r.ln * 35621406806662891438832043044043227136000 +
        r.ld * (pos * 732421875 + Tp * 12884901888000000000000)) := by
    exact_mod_cast hcheck
  rw [hT]
  have key : ((Tp : ℝ) - (Tn : ℝ)) / twoE + (-1 / 2 - (l2hi : ℝ) / 2 +
        (r.ln : ℝ) / r.ld * (2397895272 / 1000000000 : ℝ) -
        ((q11ContourMassQ : ℝ) * (lHi : ℝ) / twoE -
          ((pos : ℝ) - (neg : ℝ)) / (1099511627776 * (powerScale : ℝ)))) -
        (r.floorNum : ℝ) / r.floorDen =
      ((r.floorDen : ℝ) * (r.ln * 35621406806662891438832043044043227136000 +
          r.ld * (pos * 732421875 + Tp * 12884901888000000000000)) -
        ((r.floorNum : ℝ) * (14855280471424563298789490688000000000000 * r.ld) +
          r.floorDen * (r.ld * ((12576088123310263498037339509672787312640 +
            lHi * 5810425938448054484992) + (neg * 732421875 + Tn * 12884901888000000000000))))) /
        ((r.floorDen : ℝ) * r.ld * 14855280471424563298789490688000000000000) := by
    unfold twoE l2hi q11ContourMassQ powerScale
    push_cast
    field_simp <;> ring
  have hpos : 0 < ((r.floorDen : ℝ) * (r.ln * 35621406806662891438832043044043227136000 +
          r.ld * (pos * 732421875 + Tp * 12884901888000000000000)) -
        ((r.floorNum : ℝ) * (14855280471424563298789490688000000000000 * r.ld) +
          r.floorDen * (r.ld * ((12576088123310263498037339509672787312640 +
            lHi * 5810425938448054484992) + (neg * 732421875 + Tn * 12884901888000000000000))))) /
        ((r.floorDen : ℝ) * r.ld * 14855280471424563298789490688000000000000) :=
    div_pos (by linarith) (mul_pos (mul_pos hbR hldR) (by norm_num))
  linarith

/-! ## Row and six-row soundness -/

theorem rowLower_le_of_nu {ln ld hn hd : ℕ} (hld : 0 < ld) (hhd : 0 < hd)
    (h0 : ld ≤ 2 * ln) (hend : 10 * hn ≤ 81 * hd) {ν : ℝ}
    (hν : q11ContourPotential (-(((hn : ℝ) / hd : ℝ) : ℂ)) ≤ ν) {x : ℝ}
    (hlo : (ln : ℝ) / ld ≤ x) (hhi : x ≤ (hn : ℝ) / hd) :
    ((termsLowM ((ln : ℕ) : ℤ) ld ((hn : ℕ) : ℤ) hd q11FrequencyTermsIWeighted : ℤ) : ℝ) /
        twoE + (-1 / 2 - (l2hi : ℝ) / 2 + (ln : ℝ) / ld * (2397895272 / 1000000000 : ℝ) - ν) ≤
      q11Wmu x := by
  have hldR : (0 : ℝ) < ld := by exact_mod_cast hld
  have hhdR : (0 : ℝ) < hd := by exact_mod_cast hhd
  have h0R : (1 / 2 : ℝ) ≤ (ln : ℝ) / ld := by
    rw [le_div_iff₀ hldR]
    have : (ld : ℝ) ≤ 2 * ln := by exact_mod_cast h0
    linarith
  have hxhalf : (1 / 2 : ℝ) ≤ x := h0R.trans hlo
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hxhalf
  have hlo' : ((((ln : ℕ) : ℤ) : ℝ)) / ld ≤ x := by simpa using hlo
  have hhi' : x ≤ ((((hn : ℕ) : ℤ) : ℝ)) / hd := by simpa using hhi
  have hterms := termsLowM_le hld hhd hlo' hhi' q11FrequencyTermsIWeighted
    q11FrequencyTermsIWeighted_pos
  rw [q11FrequencyTermsIWeighted_toQ] at hterms
  have hmono := q11ContourPotential_neg_monotoneOn_weighted
    (show x ∈ Set.Ici (1 / 2) from hxhalf)
    (show ((hn : ℝ) / hd) ∈ Set.Ici (1 / 2) from le_trans hxhalf hhi) hhi
  have hcont : q11ContourPotential (Complex.ofReal (-x)) ≤ ν := by
    simpa [Complex.ofReal_neg] using hmono.trans hν
  have hlin0 := q11_log_linear_lower_tight
  have hlin : x * (2397895272 / 1000000000 : ℝ) ≤ x * (Real.log 2 + q11Lambda) :=
    mul_le_mul_of_nonneg_left (le_of_lt hlin0) (le_of_lt hxpos)
  have hl2 : Real.log 2 ≤ (l2hi : ℝ) := le_l2hi
  rw [q11Wmu_eq_frequencyTerms]
  push_cast at hterms ⊢
  linarith

theorem step_sound {r : Row} {ln ld : ℕ}
    (h : chainStep packedCoefficients r ln ld (weightedEnd ln ld) (weightedEnd r.hn r.hd) = true)
    {x : ℝ} (hlo : (r.ln : ℝ) / r.ld ≤ x) (hhi : x ≤ (r.hn : ℝ) / r.hd) :
    (r.floorNum : ℝ) / r.floorDen ≤ q11Wmu x := by
  simp only [chainStep, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, hld⟩, hb⟩, h0⟩, hend⟩, hg⟩, hc⟩ := h
  subst e1 e2
  have hW : termsLowV (Int.ofNat r.ln) r.ld (Int.ofNat r.hn) r.hd
      PrefixSpine112.q11FrequencyTermsIWeighted (weightedEnd r.ln r.ld) (weightedEnd r.hn r.hd) =
      termsLowM ((r.ln : ℕ) : ℤ) r.ld ((r.hn : ℕ) : ℤ) r.hd
        Li2Lean.P0.Q11Data.q11FrequencyTermsIWeighted :=
    termsLowV_eq _ _ _ _ _
  rw [hW] at hc
  have hnu := nu_sound hg
  have hlow := lowerCheck_sound hld hb hc
  have hhd : 0 < r.hd := by
    simp only [guardN, Bool.and_eq_true, Nat.blt_eq] at hg
    exact hg.1.1.1.1.1.1
  have hrow := rowLower_le_of_nu hld hhd h0 hend hnu.2 hlo hhi
  linarith

theorem cell_of_step {r : Row} {ln ld : ℕ}
    (h : chainStep packedCoefficients r ln ld (weightedEnd ln ld) (weightedEnd r.hn r.hd) = true)
    {x : ℝ} (hlo : ((r.toRowI.toCell.lo : ℚ) : ℝ) ≤ x)
    (hhi : x ≤ ((r.toRowI.toCell.hi : ℚ) : ℝ)) :
    ((r.toRowI.toCell.lower : ℚ) : ℝ) ≤ q11Wmu x := by
  simp only [Row.toRowI, RowI.toCell] at hlo hhi ⊢
  push_cast at hlo hhi ⊢
  exact step_sound h hlo hhi

theorem chainSix_sound {a b c d e f : Row}
    (h : chainSix packedCoefficients a b c d e f = true) :
    Q11FrequencyCellsLower (([a, b, c, d, e, f].map Row.toRowI).map RowI.toCell) := by
  unfold chainSix at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := h
  intro cell hcell x hxlo hxhi
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcell
  rcases hcell with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_of_step ha hxlo hxhi
  · exact cell_of_step hb hxlo hxhi
  · exact cell_of_step hc hxlo hxhi
  · exact cell_of_step hd hxlo hxhi
  · exact cell_of_step he hxlo hxhi
  · exact cell_of_step hf hxlo hxhi

end Li2Lean.P0.Q11Data.NatNu
end
