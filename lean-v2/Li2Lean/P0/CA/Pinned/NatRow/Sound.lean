/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.NatRow.LogTab

/-!
# Soundness of the integer pinned row checker

`natChunk_valid` has the conclusion of `Li2Lean.P0.CA.Pinned.chunk_valid` with the rational
row Boolean replaced by `NatRow.cellCheck`. The model part is the argument of `chunk_sound`;
the polynomial, hull and final comparison are proved for the exact integer evaluation.
-/

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.NatRow

open Li2Lean.F_L8
open Li2Lean.LogSegment
open Li2Lean.P0.CA.Pinned

/-! ## Integer lists as real polynomials -/

/-- The real coefficient list of an integer list. -/
def zl (l : List ℤ) : List ℝ := castL (l.map (fun z : ℤ => (z : ℚ)))

theorem zl_nil : zl [] = [] := rfl

theorem zl_cons (a : ℤ) (l : List ℤ) : zl (a :: l) = (a : ℝ) :: zl l := by
  simp [zl, castL]

theorem hornerZ_cast (l : List ℤ) (s : ℤ) :
    ((hornerZ l s : ℤ) : ℝ) = hornerR (zl l) (s : ℝ) := by
  induction l with
  | nil => simp [hornerZ, hornerR, zl_nil]
  | cons a as ih =>
      rw [zl_cons]
      simp only [hornerZ, hornerR]
      push_cast
      rw [ih]

theorem zmin_le_left (a b : ℤ) : zmin a b ≤ a := by unfold zmin; split_ifs <;> omega
theorem zmin_le_right (a b : ℤ) : zmin a b ≤ b := by unfold zmin; split_ifs <;> omega
theorem le_zmax_left (a b : ℤ) : a ≤ zmax a b := by unfold zmax; split_ifs <;> omega
theorem le_zmax_right (a b : ℤ) : b ≤ zmax a b := by unfold zmax; split_ifs <;> omega

theorem corner_lower {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  have hac : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*c :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have had : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*d :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hbc : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*c :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hbd : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*d :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hy0 : 0 ≤ y
  · have hax := mul_le_mul_of_nonneg_right hx.1 hy0
    by_cases ha0 : 0 ≤ a
    · exact hac.trans ((mul_le_mul_of_nonneg_left hy.1 ha0).trans hax)
    · exact had.trans ((mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha0)).trans hax)
  · have hbx := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy0)
    by_cases hb0 : 0 ≤ b
    · exact hbc.trans ((mul_le_mul_of_nonneg_left hy.1 hb0).trans hbx)
    · exact hbd.trans ((mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hb0)).trans hbx)

theorem corner_upper {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h := corner_lower (a := -b) (b := -a) (c := c) (d := d) (x := -x) (y := y)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ hy
  have e1 : min (min (-b * c) (-b * d)) (min (-a * c) (-a * d)) =
      -(max (max (a * c) (a * d)) (max (b * c) (b * d))) := by
    simp only [neg_mul, min_neg_neg]
    rw [max_comm (max (a * c) (a * d))]
  rw [e1] at h
  linarith

theorem zmul_mem {a b c d : ℤ} {x y : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    ((zmin (zmin (a * c) (a * d)) (zmin (b * c) (b * d)) : ℤ) : ℝ) ≤ x * y ∧
      x * y ≤ ((zmax (zmax (a * c) (a * d)) (zmax (b * c) (b * d)) : ℤ) : ℝ) := by
  have h1 := corner_lower hx hy
  have h2 := corner_upper hx hy
  have l1 : ((zmin (zmin (a * c) (a * d)) (zmin (b * c) (b * d)) : ℤ) : ℝ) ≤ (a : ℝ) * c := by
    exact_mod_cast (zmin_le_left _ _).trans (zmin_le_left _ _)
  have l2 : ((zmin (zmin (a * c) (a * d)) (zmin (b * c) (b * d)) : ℤ) : ℝ) ≤ (a : ℝ) * d := by
    exact_mod_cast (zmin_le_left _ _).trans (zmin_le_right _ _)
  have l3 : ((zmin (zmin (a * c) (a * d)) (zmin (b * c) (b * d)) : ℤ) : ℝ) ≤ (b : ℝ) * c := by
    exact_mod_cast (zmin_le_right _ _).trans (zmin_le_left _ _)
  have l4 : ((zmin (zmin (a * c) (a * d)) (zmin (b * c) (b * d)) : ℤ) : ℝ) ≤ (b : ℝ) * d := by
    exact_mod_cast (zmin_le_right _ _).trans (zmin_le_right _ _)
  have u1 : (a : ℝ) * c ≤ ((zmax (zmax (a * c) (a * d)) (zmax (b * c) (b * d)) : ℤ) : ℝ) := by
    exact_mod_cast (le_zmax_left _ _).trans (le_zmax_left _ _)
  have u2 : (a : ℝ) * d ≤ ((zmax (zmax (a * c) (a * d)) (zmax (b * c) (b * d)) : ℤ) : ℝ) := by
    exact_mod_cast (le_zmax_right _ _).trans (le_zmax_left _ _)
  have u3 : (b : ℝ) * c ≤ ((zmax (zmax (a * c) (a * d)) (zmax (b * c) (b * d)) : ℤ) : ℝ) := by
    exact_mod_cast (le_zmax_left _ _).trans (le_zmax_right _ _)
  have u4 : (b : ℝ) * d ≤ ((zmax (zmax (a * c) (a * d)) (zmax (b * c) (b * d)) : ℤ) : ℝ) := by
    exact_mod_cast (le_zmax_right _ _).trans (le_zmax_right _ _)
  exact ⟨(le_min (le_min l1 l2) (le_min l3 l4)).trans h1,
    h2.trans (max_le (max_le u1 u2) (max_le u3 u4))⟩

theorem zpt_mem (m c d : ℤ) {y : ℝ} (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    ((zmin (m * c) (m * d) : ℤ) : ℝ) ≤ (m : ℝ) * y ∧
      (m : ℝ) * y ≤ ((zmax (m * c) (m * d) : ℤ) : ℝ) := by
  have e1 : ((zmin (m * c) (m * d) : ℤ) : ℝ) ≤ (m : ℝ) * c := by exact_mod_cast zmin_le_left _ _
  have e2 : ((zmin (m * c) (m * d) : ℤ) : ℝ) ≤ (m : ℝ) * d := by exact_mod_cast zmin_le_right _ _
  have e3 : (m : ℝ) * c ≤ ((zmax (m * c) (m * d) : ℤ) : ℝ) := by exact_mod_cast le_zmax_left _ _
  have e4 : (m : ℝ) * d ≤ ((zmax (m * c) (m * d) : ℤ) : ℝ) := by exact_mod_cast le_zmax_right _ _
  rcases le_total 0 (m : ℝ) with hm | hm
  · have k1 := mul_le_mul_of_nonneg_left hy.1 hm
    have k2 := mul_le_mul_of_nonneg_left hy.2 hm
    constructor <;> linarith
  · have k1 := mul_le_mul_of_nonpos_left hy.1 hm
    have k2 := mul_le_mul_of_nonpos_left hy.2 hm
    constructor <;> linarith

theorem hdZ_sound (sa sb m : ℤ) {s : ℝ} (h1 : (sa : ℝ) ≤ s) (h2 : s ≤ sb) :
    ∀ l : List ℤ,
      ((((hdZ sa sb m l).1.1 : ℤ) : ℝ) ≤ hornerR (zl l) s ∧
          hornerR (zl l) s ≤ (((hdZ sa sb m l).1.2 : ℤ) : ℝ)) ∧
        ((((hdZ sa sb m l).2.1 : ℤ) : ℝ) ≤ ddR (zl l) s m ∧
          ddR (zl l) s m ≤ (((hdZ sa sb m l).2.2 : ℤ) : ℝ))
  | [] => by simp [hdZ, hornerR, ddR, zl_nil]
  | a :: as => by
      obtain ⟨⟨v1, v2⟩, ⟨d1, d2⟩⟩ := hdZ_sound sa sb m h1 h2 as
      have hv := zmul_mem ⟨h1, h2⟩ ⟨v1, v2⟩
      have hd := zpt_mem m _ _ ⟨d1, d2⟩
      rw [zl_cons]
      simp only [hdZ, hornerR, ddR]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hv.1, hv.2, hd.1, hd.2]

theorem zabs_ge (a : ℤ) : a ≤ zabs a ∧ -a ≤ zabs a :=
  ⟨le_zmax_left _ _, le_zmax_right _ _⟩

theorem polyNum_le (q : List ℤ) (sa sb sm : ℤ) (hm : 2 * sm = sa + sb) {s : ℝ}
    (h1 : (sa : ℝ) ≤ s) (h2 : s ≤ sb) :
    ((polyNum q sa sb sm : ℤ) : ℝ) ≤ 2 * hornerR (zl q) s := by
  obtain ⟨-, ⟨d1, d2⟩⟩ := hdZ_sound sa sb sm h1 h2 q
  have hsub := hornerR_sub_eq (zl q) s (sm : ℝ)
  have hc := hornerZ_cast q sm
  have a1 := zabs_ge (hdZ sa sb sm q).2.1
  have a2 := zabs_ge (hdZ sa sb sm q).2.2
  have m1 := le_zmax_left (zabs (hdZ sa sb sm q).2.1) (zabs (hdZ sa sb sm q).2.2)
  have m2 := le_zmax_right (zabs (hdZ sa sb sm q).2.1) (zabs (hdZ sa sb sm q).2.2)
  set M : ℤ := zmax (zabs (hdZ sa sb sm q).2.1) (zabs (hdZ sa sb sm q).2.2) with hMdef
  have b1z : -M ≤ (hdZ sa sb sm q).2.1 := by omega
  have b2z : (hdZ sa sb sm q).2.2 ≤ M := by omega
  have b1 : ((-M : ℤ) : ℝ) ≤ (((hdZ sa sb sm q).2.1 : ℤ) : ℝ) := by exact_mod_cast b1z
  have b2 : (((hdZ sa sb sm q).2.2 : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast b2z
  push_cast at b1
  have hD : |ddR (zl q) s sm| ≤ (M : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hmR : 2 * (sm : ℝ) = sa + sb := by exact_mod_cast hm
  have hdist : |s - sm| ≤ ((sb : ℝ) - sa) / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hprod : |(s - sm) * ddR (zl q) s sm| ≤ ((sb : ℝ) - sa) / 2 * M := by
    rw [abs_mul]
    exact mul_le_mul hdist hD (abs_nonneg _) (le_trans (abs_nonneg _) hdist)
  have hlow := (abs_le.mp hprod).1
  have hval : ((polyNum q sa sb sm : ℤ) : ℝ) = 2 * (hornerZ q sm : ℝ) - (M : ℝ) * ((sb : ℝ) - sa) := by
    simp only [polyNum, ← hMdef]; push_cast; ring
  rw [hval, hc]
  nlinarith

/-! ## The polynomial scaling -/

theorem scaleOK_horner : ∀ (p : List ℚ) (q : List ℤ), scaleOK p q = true → ∀ t : ℝ,
    hornerR (zl q) (16384 * t) * 16384 = (scaleS : ℝ) * 16384 ^ p.length * hornerR (castL p) t
  | [], [], _, t => by simp [zl_nil, castL, hornerR]
  | a :: as, b :: bs, h, t => by
      simp only [scaleOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hab, hrest⟩ := h
      have ih := scaleOK_horner as bs hrest t
      have hb : (b : ℝ) = (a : ℝ) * ((scaleS : ℝ) * 16384 ^ as.length) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) hab
        push_cast at this
        exact this.symm
      rw [zl_cons]
      simp only [hornerR, castL, List.length_cons, pow_succ]
      rw [hb]
      linear_combination (16384 * t) * ih
  | [], _ :: _, h, _ => by simp [scaleOK] at h
  | _ :: _, [], h, _ => by simp [scaleOK] at h

/-! ## The logarithmic hulls -/

theorem scaleS_pos : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]

theorem fLo_le (u : ℤ) (hu : -256 ≤ u ∧ u ≤ 256) :
    ((fLo u : ℤ) : ℝ) / (8192 * scaleS) ≤ primitive ((u : ℝ) / 8192) := by
  have hS := scaleS_pos
  unfold fLo primitive
  split_ifs with h0 hp
  · subst h0; simp
  · have e : ((u.natAbs : ℕ) : ℤ) = u := Int.natAbs_of_nonneg (le_of_lt hp)
    have eR : ((u.natAbs : ℕ) : ℝ) = (u : ℝ) := by rw [← Int.cast_natCast, e]
    obtain ⟨l1, -⟩ := log_bounds (n := u.natAbs) (by omega) (by omega)
    rw [eR] at l1
    have hv : (0 : ℝ) < (u : ℝ) / 8192 := by
      have : (0 : ℝ) < u := by exact_mod_cast hp
      positivity
    have key : -((negLo u.natAbs : ℝ)) / (scaleS : ℝ) - 1 ≤ Real.log |(u : ℝ) / 8192| - 1 := by
      rw [abs_of_pos hv]; linarith
    have hm := mul_le_mul_of_nonneg_left key hv.le
    have hq : (((u * (-((negLo u.natAbs : ℕ) : ℤ) - scaleS)) : ℤ) : ℝ) / (8192 * scaleS) =
        (u : ℝ) / 8192 * (-((negLo u.natAbs : ℝ)) / (scaleS : ℝ) - 1) := by
      push_cast; first | (field_simp; ring) | field_simp
    rw [hq]; exact hm
  · have hn : u < 0 := by omega
    have e : ((u.natAbs : ℕ) : ℤ) = -u := Int.ofNat_natAbs_of_nonpos (le_of_lt hn)
    have eR : ((u.natAbs : ℕ) : ℝ) = -(u : ℝ) := by rw [← Int.cast_natCast, e, Int.cast_neg]
    obtain ⟨-, l2⟩ := log_bounds (n := u.natAbs) (by omega) (by omega)
    rw [eR] at l2
    have hv : (u : ℝ) / 8192 < 0 := by
      have : (u : ℝ) < 0 := by exact_mod_cast hn
      linarith
    have key : Real.log |(u : ℝ) / 8192| - 1 ≤ -((negHi u.natAbs : ℝ)) / (scaleS : ℝ) - 1 := by
      rw [abs_of_neg hv]
      have : -((u : ℝ) / 8192) = -(u : ℝ) / 8192 := by ring
      rw [this]; linarith
    have hm := mul_le_mul_of_nonpos_left key hv.le
    have hq : (((u * (-((negHi u.natAbs : ℕ) : ℤ) - scaleS)) : ℤ) : ℝ) / (8192 * scaleS) =
        (u : ℝ) / 8192 * (-((negHi u.natAbs : ℝ)) / (scaleS : ℝ) - 1) := by
      push_cast; first | (field_simp; ring) | field_simp
    rw [hq]; exact hm

theorem le_fHi (u : ℤ) (hu : -256 ≤ u ∧ u ≤ 256) :
    primitive ((u : ℝ) / 8192) ≤ ((fHi u : ℤ) : ℝ) / (8192 * scaleS) := by
  have hS := scaleS_pos
  unfold fHi primitive
  split_ifs with h0 hp
  · subst h0; simp
  · have e : ((u.natAbs : ℕ) : ℤ) = u := Int.natAbs_of_nonneg (le_of_lt hp)
    have eR : ((u.natAbs : ℕ) : ℝ) = (u : ℝ) := by rw [← Int.cast_natCast, e]
    obtain ⟨-, l2⟩ := log_bounds (n := u.natAbs) (by omega) (by omega)
    rw [eR] at l2
    have hv : (0 : ℝ) < (u : ℝ) / 8192 := by
      have : (0 : ℝ) < u := by exact_mod_cast hp
      positivity
    have key : Real.log |(u : ℝ) / 8192| - 1 ≤ -((negHi u.natAbs : ℝ)) / (scaleS : ℝ) - 1 := by
      rw [abs_of_pos hv]; linarith
    have hm := mul_le_mul_of_nonneg_left key hv.le
    have hq : (((u * (-((negHi u.natAbs : ℕ) : ℤ) - scaleS)) : ℤ) : ℝ) / (8192 * scaleS) =
        (u : ℝ) / 8192 * (-((negHi u.natAbs : ℝ)) / (scaleS : ℝ) - 1) := by
      push_cast; first | (field_simp; ring) | field_simp
    rw [hq]; exact hm
  · have hn : u < 0 := by omega
    have e : ((u.natAbs : ℕ) : ℤ) = -u := Int.ofNat_natAbs_of_nonpos (le_of_lt hn)
    have eR : ((u.natAbs : ℕ) : ℝ) = -(u : ℝ) := by rw [← Int.cast_natCast, e, Int.cast_neg]
    obtain ⟨l1, -⟩ := log_bounds (n := u.natAbs) (by omega) (by omega)
    rw [eR] at l1
    have hv : (u : ℝ) / 8192 < 0 := by
      have : (u : ℝ) < 0 := by exact_mod_cast hn
      linarith
    have key : -((negLo u.natAbs : ℝ)) / (scaleS : ℝ) - 1 ≤ Real.log |(u : ℝ) / 8192| - 1 := by
      rw [abs_of_neg hv]
      have : -((u : ℝ) / 8192) = -(u : ℝ) / 8192 := by ring
      rw [this]; linarith
    have hm := mul_le_mul_of_nonpos_left key hv.le
    have hq : (((u * (-((negLo u.natAbs : ℕ) : ℤ) - scaleS)) : ℤ) : ℝ) / (8192 * scaleS) =
        (u : ℝ) / 8192 * (-((negLo u.natAbs : ℝ)) / (scaleS : ℝ) - 1) := by
      push_cast; first | (field_simp; ring) | field_simp
    rw [hq]; exact hm

theorem hull_le (cn cd : ℤ) (hcd : 0 < cd) (C : ℚ) (hC : C = (cn : ℚ) / (cd : ℚ))
    (L H off : ℤ) (hLH : L ≤ H) (hok : hullOKZ (L - off) (H - off) = true)
    {x : ℝ} (hlo : (L : ℝ) / 8192 ≤ x) (hhi : x ≤ (H : ℝ) / 8192) :
    ((hullNum cn (L - off) (H - off) : ℤ) : ℝ) / ((cd : ℝ) * 8192 * scaleS) ≤
      (C : ℝ) * primitive (x + -(off : ℝ) / 8192) := by
  simp only [hullOKZ, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hok
  have hS := scaleS_pos
  have hcdR : (0 : ℝ) < cd := by exact_mod_cast hcd
  have hCR : (C : ℝ) = (cn : ℝ) / (cd : ℝ) := by rw [hC]; norm_num
  have r1 : (-(1 / 3) : ℝ) ≤ ((L - off : ℤ) : ℝ) / 8192 := by
    have : (-8192 : ℝ) ≤ 3 * ((L - off : ℤ) : ℝ) := by exact_mod_cast k1
    linarith
  have r2 : ((H - off : ℤ) : ℝ) / 8192 ≤ 1 / 3 := by
    have : 3 * ((H - off : ℤ) : ℝ) ≤ 8192 := by exact_mod_cast k2
    linarith
  have hLHz : L - off ≤ H - off := by omega
  have hLHR : ((L - off : ℤ) : ℝ) ≤ ((H - off : ℤ) : ℝ) := by exact_mod_cast hLHz
  have y1 : ((L - off : ℤ) : ℝ) / 8192 ≤ x + -(off : ℝ) / 8192 := by push_cast; linarith
  have y2 : x + -(off : ℝ) / 8192 ≤ ((H - off : ℤ) : ℝ) / 8192 := by push_cast; linarith
  unfold hullNum
  split_ifs with h0 hp
  · subst h0; simp [hCR]
  · have hA : primitive (((H - off : ℤ) : ℝ) / 8192) ≤ primitive (x + -(off : ℝ) / 8192) :=
      primitive_antitone ⟨by linarith, by linarith⟩ ⟨by linarith, r2⟩ y2
    have hF := fLo_le (H - off) ⟨by omega, k4⟩
    have hCpos : (0 : ℝ) ≤ (C : ℝ) := by
      rw [hCR]; have : (0 : ℝ) < cn := by exact_mod_cast hp
      exact div_nonneg this.le hcdR.le
    have hq : ((cn * fLo (H - off) : ℤ) : ℝ) / ((cd : ℝ) * 8192 * scaleS) =
        (C : ℝ) * (((fLo (H - off) : ℤ) : ℝ) / (8192 * scaleS)) := by
      rw [hCR]; push_cast; ring
    rw [hq]
    exact mul_le_mul_of_nonneg_left (hF.trans hA) hCpos
  · have hn : cn < 0 := by omega
    have hA : primitive (x + -(off : ℝ) / 8192) ≤ primitive (((L - off : ℤ) : ℝ) / 8192) :=
      primitive_antitone ⟨r1, by linarith⟩ ⟨by linarith, by linarith⟩ y1
    have hF := le_fHi (L - off) ⟨k3, by omega⟩
    have hCneg : (C : ℝ) ≤ 0 := by
      rw [hCR]; have : (cn : ℝ) < 0 := by exact_mod_cast hn
      exact div_nonpos_of_nonpos_of_nonneg this.le hcdR.le
    have hq : ((cn * fHi (L - off) : ℤ) : ℝ) / ((cd : ℝ) * 8192 * scaleS) =
        (C : ℝ) * (((fHi (L - off) : ℤ) : ℝ) / (8192 * scaleS)) := by
      rw [hCR]; push_cast; ring
    rw [hq]
    exact mul_le_mul_of_nonpos_left (hA.trans hF) hCneg

/-! ## Cells, the model part and the final comparison -/

theorem cellX_spec (q : ℚ) (h : gridOK q = true) : (q : ℝ) = (cellX q : ℝ) / 8192 := by
  simp only [gridOK, decide_eq_true_eq] at h
  have hd : q.den * (8192 / q.den) = 8192 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
  have hd' : (q.den : ℝ) * ((8192 / q.den : ℕ) : ℝ) = 8192 := by exact_mod_cast hd
  have hk : ((8192 / q.den : ℕ) : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd'; norm_num at hd'
  unfold cellX
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, ← hd', mul_div_mul_right _ _ hk]

theorem model_lower (j : ℕ) (hj : j < 32) (p : List ℚ) (e aL aR : ℚ)
    (hm : modelCheck j p e aL aR = true) (x : ℝ)
    (hx1 : ((chunkX0 j - chunkRho : ℚ) : ℝ) ≤ x) (hx2 : x ≤ ((chunkX0 j + chunkRho : ℚ) : ℝ)) :
    (aL : ℝ) * primitive (x + chunkSL j) + (aR : ℝ) * primitive (x + chunkSR j) +
      (hornerR (castL p) (x - chunkX0 j) - e) ≤
      Li2Lean.P0.ConfigContourSelfPotential.pinnedWeta x := by
  simp only [modelCheck, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨hok, haL, haR⟩, heps⟩ := hm
  have hρ : (0 : ℚ) < chunkRho := by norm_num [chunkRho]
  set x0 := chunkX0 j
  set t : ℝ := x - x0 with htdef
  have hjR : (j : ℝ) ≤ 31 := by exact_mod_cast (by omega : j ≤ 31)
  have ht : |t| ≤ (chunkRho : ℝ) := by
    have h1 := hx1
    have h2 := hx2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hx14 : (1 / 4 : ℝ) ≤ x := by
    have : ((x0 - chunkRho : ℚ) : ℝ) = 1 / 4 + (j : ℝ) / 32 := by
      simp only [x0, chunkX0, chunkRho]; push_cast; ring
    have h0 : (0 : ℝ) ≤ j := by positivity
    linarith
  have hx54 : x ≤ 5 / 4 := by
    have : ((x0 + chunkRho : ℚ) : ℝ) = 1 / 4 + ((j : ℝ) + 1) / 32 := by
      simp only [x0, chunkX0, chunkRho]; push_cast; ring
    linarith
  obtain ⟨g, hg, hsplit⟩ := splitAll_sound x0 chunkRho (chunkSL j) (chunkSR j)
    seriesDegree hρ wetaTerms hok
  have haL' : (splitAll x0 chunkRho (chunkSL j) (chunkSR j) seriesDegree wetaTerms).accL = aL :=
    haL
  have haR' : (splitAll x0 chunkRho (chunkSL j) (chunkSR j) seriesDegree wetaTerms).accR = aR :=
    haR
  have hxeq : (x0 : ℝ) + t = x := by rw [htdef]; ring
  have hfull : (chunkModel j).Holds (fun t => g t + 2 * contourQ ((x0 : ℝ) + t) +
      -(((x0 : ℝ) + t) * Real.log 2) + constK) chunkRho := by
    unfold chunkModel
    apply Model.round_holds
    have hc := (contourAux_spec x0 chunkRho 49 le_rfl).2
    have hc' : (contourAux x0 49).1.Holds (fun t => 2 * contourQ ((x0 : ℝ) + t)) chunkRho := by
      intro t ht
      obtain ⟨cs, hcs, he⟩ := hc t ht
      refine ⟨cs, hcs, ?_⟩
      beta_reduce at he ⊢
      unfold contourQ; rw [Finset.mul_sum]; exact he
    exact Model.add_holds (Model.add_holds (Model.add_holds hg hc') (linModel_holds x0 _))
      (constModel_holds _)
  have hpoint := Model.point_sound (le_of_lt hρ) hfull p ht
  simp only [hxeq] at hpoint
  have hepsR : (((chunkModel j).eps + normErr chunkRho (chunkModel j).coeffs p : ℚ) : ℝ) ≤ e := by
    exact_mod_cast heps
  have hW := pinnedWeta_terms x hx14 hx54
  have hs := hsplit t
  rw [hxeq, haL', haR'] at hs
  have hab := (abs_le.mp hpoint).1
  rw [hW, hs]
  linarith

theorem frac_le {x n d A B C E a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hd : 0 < d) (hx : x = n / d)
    (h : n * (a * b * c * e) ≤ d * (A * b * c * e + B * a * c * e + C * a * b * e - E * a * b * c)) :
    x ≤ A / a + B / b + C / c - E / e := by
  have hP : 0 < a * b * c * e := by positivity
  have hsum : A / a + B / b + C / c - E / e =
      (A * b * c * e + B * a * c * e + C * a * b * e - E * a * b * c) / (a * b * c * e) := by
    first | (field_simp; ring) | field_simp
  rw [hx, hsum, div_le_div_iff₀ hd hP]
  linarith

theorem cell_lower (j : ℕ) (hj : j < 32) (p : List ℚ) (e aL aR : ℚ)
    (hm : modelCheck j p e aL aR = true) (w : Params) (hw : paramsOK p e aL aR w = true)
    (c : ReceiptCell) (hc : cellCheck j w c = true) (x : ℝ)
    (hxlo : (c.lo : ℝ) ≤ x) (hxhi : x ≤ (c.hi : ℝ)) :
    (c.lower : ℝ) ≤ Li2Lean.P0.ConfigContourSelfPotential.pinnedWeta x := by
  simp only [paramsOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hsc⟩, hed⟩, had⟩, hbd⟩, he⟩, haL⟩, haR⟩ := hw
  simp only [cellCheck, rowOK, geomOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hg1, hg2⟩, ⟨⟨⟨⟨g1, g2⟩, g3⟩, hokL⟩, hokR⟩, hb⟩ := hc
  set L := cellX c.lo with hLdef
  set H := cellX c.hi with hHdef
  have hloR := cellX_spec c.lo hg1
  have hhiR := cellX_spec c.hi hg2
  rw [← hLdef] at hloR
  rw [← hHdef] at hhiR
  rw [hloR] at hxlo
  rw [hhiR] at hxhi
  have hS := scaleS_pos
  -- geometry and the model part
  have hX1 : ((chunkX0 j - chunkRho : ℚ) : ℝ) = ((2048 + 256 * (j : ℤ) : ℤ) : ℝ) / 8192 := by
    simp only [chunkX0, chunkRho]; push_cast; ring
  have hX2 : ((chunkX0 j + chunkRho : ℚ) : ℝ) = ((2304 + 256 * (j : ℤ) : ℤ) : ℝ) / 8192 := by
    simp only [chunkX0, chunkRho]; push_cast; ring
  have hX0 : ((chunkX0 j : ℚ) : ℝ) = ((2176 + 256 * (j : ℤ) : ℤ) : ℝ) / 8192 := by
    simp only [chunkX0]; push_cast; ring
  have hsL : ((chunkSL j : ℚ) : ℝ) = -((2048 + 256 * (j : ℤ) : ℤ) : ℝ) / 8192 := by
    simp only [chunkSL]; push_cast; ring
  have hsR : ((chunkSR j : ℚ) : ℝ) = -((2304 + 256 * (j : ℤ) : ℤ) : ℝ) / 8192 := by
    simp only [chunkSR]; push_cast; ring
  have g1R : ((2048 + 256 * (j : ℤ) : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast g1
  have g3R : (H : ℝ) ≤ ((2304 + 256 * (j : ℤ) : ℤ) : ℝ) := by exact_mod_cast g3
  have hM := model_lower j hj p e aL aR hm x (by rw [hX1]; linarith) (by rw [hX2]; linarith)
  rw [hsL, hsR, hX0] at hM
  -- hulls
  have hHL := hull_le w.an w.ad had aL haL L H (2048 + 256 * (j : ℤ)) g2 hokL hxlo hxhi
  have hHR := hull_le w.bn w.bd hbd aR haR L H (2304 + 256 * (j : ℤ)) g2 hokR hxlo hxhi
  -- polynomial
  set X0 : ℤ := 2176 + 256 * (j : ℤ) with hX0def
  have hpoly := polyNum_le w.q (2 * (L - X0)) (2 * (H - X0)) (L + H - 2 * X0) (by ring)
    (s := 16384 * (x - (X0 : ℝ) / 8192)) (by push_cast; linarith) (by push_cast; linarith)
  have hscale := scaleOK_horner p w.q hsc (x - (X0 : ℝ) / 8192)
  rw [hlen] at hscale
  have hKP : (scaleKP : ℝ) = 16384 ^ 19 := by norm_num [scaleKP]
  have hpolyR : ((polyNum w.q (2 * (L - X0)) (2 * (H - X0)) (L + H - 2 * X0) : ℤ) : ℝ) /
      (2 * scaleS * scaleKP) ≤ hornerR (castL p) (x - (X0 : ℝ) / 8192) := by
    rw [div_le_iff₀ (by rw [hKP]; exact mul_pos (mul_pos two_pos hS) (by positivity)), hKP]
    have h20 : (16384 : ℝ) ^ 20 = 16384 ^ 19 * 16384 := by norm_num
    rw [h20] at hscale
    linarith [hpoly, hscale]
  -- the error and the final comparison
  have heR : (e : ℝ) = (w.en : ℝ) / (w.ed : ℝ) := by rw [he]; norm_num
  have hedR : (0 : ℝ) < w.ed := by exact_mod_cast hed
  have hadR : (0 : ℝ) < w.ad := by exact_mod_cast had
  have hbdR : (0 : ℝ) < w.bd := by exact_mod_cast hbd
  have hlowR : (c.lower : ℝ) = (c.lower.num : ℝ) / ((c.lower.den : ℤ) : ℝ) := by
    rw [Rat.cast_def, Int.cast_natCast]
  have hden : (0 : ℝ) < ((c.lower.den : ℤ) : ℝ) := by exact_mod_cast c.lower.den_pos
  have hfin := frac_le (x := (c.lower : ℝ))
    (A := ((hullNum w.an (L - (2048 + 256 * (j : ℤ))) (H - (2048 + 256 * (j : ℤ))) : ℤ) : ℝ))
    (B := ((hullNum w.bn (L - (2304 + 256 * (j : ℤ))) (H - (2304 + 256 * (j : ℤ))) : ℤ) : ℝ))
    (C := ((polyNum w.q (2 * (L - X0)) (2 * (H - X0)) (L + H - 2 * X0) : ℤ) : ℝ))
    (E := (w.en : ℝ))
    (a := (w.ad : ℝ) * 8192 * scaleS) (b := (w.bd : ℝ) * 8192 * scaleS)
    (c := 2 * (scaleS : ℝ) * scaleKP) (e := (w.ed : ℝ))
    (mul_pos (mul_pos hadR (by norm_num)) hS) (mul_pos (mul_pos hbdR (by norm_num)) hS)
    (by rw [hKP]; exact mul_pos (mul_pos two_pos hS) (by positivity)) hedR hden hlowR
    (by
      simp only [boundOK, decide_eq_true_eq] at hb
      exact_mod_cast hb)
  rw [heR] at hM
  linarith

theorem natChunk_valid (j : ℕ) (hj : j < 32) (p : List ℚ) (e aL aR : ℚ)
    (hm : modelCheck j p e aL aR = true) (w : Params) (hw : paramsOK p e aL aR w = true)
    (rows : List ReceiptCell) (hr : rows.all (cellCheck j w) = true) :
    ∀ c ∈ rows, ∀ hcw : c.lo ≤ c.hi,
      c.modelRemainderValid Li2Lean.P0.ConfigContourSelfPotential.pinnedWeta hcw := by
  intro c hc hcw
  rw [List.all_eq_true] at hr
  exact modelRemainderValid_of_lower hcw (fun x hxlo hxhi =>
    cell_lower j hj p e aL aR hm w hw c (hr c hc) x hxlo hxhi)

end Li2Lean.P0.CA.Pinned.NatRow
end
