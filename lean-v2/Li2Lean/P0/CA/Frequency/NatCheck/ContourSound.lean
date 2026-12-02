module
public import Li2Lean.P0.CA.Frequency.NatCheck.TermSound

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Li2Lean.P0.CA.Frequency.NatCheck

open Li2Lean.LogSegment

theorem cdiv_scale (a b z : Nat) (hb : 0 < b) (hz : 0 < z) :
    cdiv (z * a) (z * b) = cdiv a b := by
  unfold cdiv
  rw [← Nat.mul_add, ← Nat.div_div_eq_div_mul]
  have cancel : (z * (a + b) - 1) / z = a + b - 1 := by
    have hm : 1 ≤ a + b := by omega
    rw [show z * (a + b) = (a + b - 1) * z + z by
      have hx : a + b - 1 + 1 = a + b := by omega
      calc z * (a + b) = z * (a + b - 1 + 1) := congrArg (z * ·) hx.symm
        _ = _ := by ring]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul]
      omega
  exact congrArg (· / b) cancel

theorem mul_le_cancel {z a b : Nat} (hz : 0 < z) :
    z * a ≤ z * b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    have hlt : b < a := by omega
    have hn := Nat.mul_lt_mul_of_pos_left hlt hz
    omega
  · exact Nat.mul_le_mul_left z

theorem dbl_scale (fuel a b k z : Nat) (hz : 0 < z) :
    dblLoop fuel (z * a) (z * b) k = (z * (dblLoop fuel a b k).1, (dblLoop fuel a b k).2) := by
  induction fuel generalizing b k with
  | zero => rfl
  | succ fuel ih =>
    have twice : 2 * (z * b) = z * (2 * b) := by ring
    have comp : z * (2 * b) ≤ z * a ↔ 2 * b ≤ a := mul_le_cancel hz
    simp only [dblLoop, twice, comp]
    split_ifs <;> first | exact ih _ _ | rfl

theorem rem_scale (v a b z : Nat) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    remHi v (z * a) (z * b) = remHi v a b := by
  unfold remHi
  rw [show 2 * v ^ (2 * nLog + 1) * (z * a + z * b) ^ 2 =
      z ^ 2 * (2 * v ^ (2 * nLog + 1) * (a + b) ^ 2) by ring,
    show twoE ^ (2 * nLog) * (4 * (z * a) * (z * b)) =
      z ^ 2 * (twoE ^ (2 * nLog) * (4 * a * b)) by ring]
  have hE := twoE_pos
  apply cdiv_scale <;> positivity

theorem logCore_scale (a b k z : Nat) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    logCore (z * a) (z * b) k = logCore a b k := by
  have mantissa : (z * a - z * b) * twoE / (z * a + z * b) =
      (a - b) * twoE / (a + b) := by
    rw [← Nat.mul_sub_left_distrib, Nat.mul_assoc, ← Nat.mul_add,
      Nat.mul_div_mul_left _ _ hz]
  unfold logCore
  rw [mantissa, rem_scale _ _ _ _ ha hb hz]

theorem logMantGe_scale (a b z : Nat) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    logMantGe (z * a) (z * b) = logMantGe a b := by
  have hB : ∀ fuel k, 0 < (dblLoop fuel a b k).1 := by
    intro fuel
    induction fuel generalizing b with
    | zero => intro k; exact hb
    | succ fuel ih =>
      intro k
      simp only [dblLoop]
      split_ifs
      · exact ih (2 * b) (by omega) (k + 1)
      · exact hb
  unfold logMantGe
  rw [dbl_scale _ _ _ _ _ hz]
  exact logCore_scale _ _ _ _ ha (hB _ _) hz

theorem logMant_scale (a b z : Nat) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    logMant (z * a) (z * b) = logMant a b := by
  have comp : z * b ≤ z * a ↔ b ≤ a := mul_le_cancel hz
  simp only [logMant, comp, logMantGe_scale _ _ _ ha hb hz, logMantGe_scale _ _ _ hb ha hz]

theorem logMant_fraction (a b : Nat) (r : Rat) (ha : 0 < a) (hb : 0 < b)
    (hr : r = (a : Rat) / b) :
    logMant r.num.natAbs r.den = logMant a b := by
  have hrpos : 0 < r := by rw [hr]; positivity
  have hp : 0 < r.num := Rat.num_pos.mpr hrpos
  have hn : 0 < r.num.natAbs := Int.natAbs_pos.mpr hp.ne'
  have hnum : (r.num.natAbs : Int) = r.num := by omega
  have hcast : (r.num.natAbs : Rat) = (r.num : Rat) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : Int => (z : Rat)) hnum
  have hx : (r.num.natAbs : Rat) / r.den = (a : Rat) / b := by
    rw [hcast, Rat.num_div_den, hr]
  have heq : r.den * a = b * r.num.natAbs := by
    have h := (div_eq_div_iff (by positivity : (r.den : Rat) ≠ 0)
      (by positivity : (b : Rat) ≠ 0)).mp hx
    have h' : (r.num.natAbs * b : Nat) = a * r.den := by exact_mod_cast h
    exact (Nat.mul_comm _ _).trans (h'.symm.trans (Nat.mul_comm _ _))
  calc
    logMant r.num.natAbs r.den = logMant (b * r.num.natAbs) (b * r.den) :=
      (logMant_scale _ _ _ hn r.den_pos hb).symm
    _ = logMant (r.den * a) (r.den * b) := by rw [heq, Nat.mul_comm r.den b]
    _ = logMant a b := logMant_scale _ _ _ ha hb r.den_pos

theorem rat_floor_div (a b : Nat) (hb : 0 < b) :
    ⌊(a : Rat) / b⌋ = (a / b : Nat) := by
  apply Int.floor_eq_iff.mpr
  have hB : (0 : Rat) < b := by positivity
  constructor
  · rw [Int.cast_natCast, le_div_iff₀ hB]
    exact_mod_cast (Nat.div_mul_le_self a b)
  · rw [Int.cast_natCast, div_lt_iff₀ hB]
    exact_mod_cast (Nat.mul_comm b (a / b + 1) ▸ Nat.lt_mul_div_succ a hb)

theorem rat_ceil_div (a b : Nat) (hb : 0 < b) :
    ⌈(a : Rat) / b⌉ = (cdiv a b : Nat) := by
  cases a with
  | zero =>
    have hd : cdiv 0 b = 0 := by
      unfold cdiv
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega : b - 1 < b)]
    rw [hd, Nat.cast_zero, zero_div]
    rfl
  | succ a =>
    rw [cdiv_succ _ _ hb]
    apply Int.ceil_eq_iff.mpr
    have hB : (0 : Rat) < b := by positivity
    constructor
    · rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
          lt_div_iff₀ hB]
      have h := Nat.div_mul_le_self a b
      exact_mod_cast (show a / b * b < a + 1 by omega)
    · rw [Int.cast_natCast, div_le_iff₀ hB]
      exact_mod_cast (show a + 1 ≤ (a / b + 1) * b from
        Nat.succ_le_of_lt (by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ a hb))

theorem squareBound_sound (n k : Nat) (hs : squareBound n k = true) : Nat.sqrt n = k := by
  simp only [squareBound, Bool.and_eq_true, decide_eq_true_eq] at hs
  have h := Nat.sqrt_le' n
  have j : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  by_contra hn
  rcases lt_or_gt_of_ne hn with hs' | hs'
  · have := Nat.pow_le_pow_left (show Nat.sqrt n + 1 ≤ k by omega) 2
    omega
  · have := Nat.pow_le_pow_left (show k + 1 ≤ Nat.sqrt n by omega) 2
    omega

def endpoint (row : Row) : Rat := ((row.r : Int) : Rat) / row.h

theorem center_eq (row : Row) (hh : 0 < row.h) :
    endpoint row + 11281 / 10000 = (centerNum row : Rat) / centerDen row := by
  have hh0 : (row.h : Rat) ≠ 0 := by positivity
  simp only [endpoint, centerNum, centerDen]
  push_cast
  field_simp

theorem scaled_disc_eq (row : Row) (hh : 0 < row.h)
    (hc : discCut row ≤ centerNum row ^ 2) :
    discQ (endpoint row) * roundScale ^ 2 =
      (discNum row : Rat) / (centerDen row ^ 2 : Nat) := by
  have hh0 : (row.h : Rat) ≠ 0 := by positivity
  unfold discQ discNum
  rw [center_eq row hh]
  push_cast [Nat.cast_sub hc]
  unfold centerDen discCut sigmaScale roundScale cScaleQ cRatioQ
  push_cast
  field_simp
  ring

theorem normalize_radius (a b s root : Nat) (hb : 0 < b) (hs : 0 < s) :
    ((a : Rat) / b + (root : Rat) / s) / 2 =
      ((s * a + b * root : Nat) : Rat) / (2 * b * s : Nat) := by
  have hb0 : (b : Rat) ≠ 0 := by positivity
  have hs0 : (s : Rat) ≠ 0 := by positivity
  push_cast
  field_simp

theorem floor_scaled (x : Rat) (a b : Nat) (hb : 0 < b)
    (h : x = (a : Rat) / b) : ⌊x⌋₊ = a / b := by
  calc
    ⌊x⌋₊ = (⌊x⌋ : Int).toNat := rfl
    _ = (⌊(a : Rat) / b⌋ : Int).toNat :=
      congrArg (fun y : Rat => (⌊y⌋ : Int).toNat) h
    _ = a / b := (congrArg Int.toNat (rat_floor_div a b hb)).trans (Int.toNat_natCast _)

theorem ceil_scaled (x : Rat) (a b : Nat) (hb : 0 < b)
    (h : x = (a : Rat) / b) : ⌈x⌉₊ = cdiv a b := by
  calc
    ⌈x⌉₊ = (⌈x⌉ : Int).toNat := rfl
    _ = (⌈(a : Rat) / b⌉ : Int).toNat :=
      congrArg (fun y : Rat => (⌈y⌉ : Int).toNat) h
    _ = cdiv a b := (congrArg Int.toNat (rat_ceil_div a b hb)).trans (Int.toNat_natCast _)

theorem sqrt_low_eq (s d : Rat) (a b root : Nat) (hb : 0 < b)
    (hs : d * s ^ 2 = (a : Rat) / b)
    (h : squareBound (a / b) root = true) :
    sqrtLoAt s d = (root : Rat) / s := by
  apply congrArg (fun k : Nat => (k : Rat) / s)
  exact (congrArg Nat.sqrt (floor_scaled _ _ _ hb hs)).trans (squareBound_sound _ _ h)

theorem sqrt_high_eq (s d : Rat) (a b root : Nat) (hb : 0 < b)
    (hs : d * s ^ 2 = (a : Rat) / b)
    (h : squareBound (cdiv a b) root = true) :
    sqrtHiAt s d = ((root + 1 : Nat) : Rat) / s := by
  apply congrArg (fun k : Nat => ((k + 1 : Nat) : Rat) / s)
  exact (congrArg Nat.sqrt (ceil_scaled _ _ _ hb hs)).trans (squareBound_sound _ _ h)

theorem radius_eq (row : Row) (hh : 0 < row.h)
    (hc : discCut row ≤ centerNum row ^ 2)
    (hl : squareBound (discNum row / centerDen row ^ 2) row.lowRoot = true)
    (hu : squareBound (cdiv (discNum row) (centerDen row ^ 2)) row.highRoot = true) :
    rloOf (endpoint row) = (radiusNum row row.lowRoot : Rat) / radiusDen row ∧
    rhiOf (endpoint row) = (radiusNum row (row.highRoot + 1) : Rat) / radiusDen row := by
  have hd : 0 < centerDen row := by unfold centerDen; positivity
  have hsq : 0 < centerDen row ^ 2 := Nat.pow_pos hd
  have hs := scaled_disc_eq row hh hc
  have hscale : 0 < sigmaScale := by decide
  have hscale_eq : roundScale = (sigmaScale : Rat) := rfl
  have hcenter := center_eq row hh
  have hlo := sqrt_low_eq _ _ _ _ _ hsq hs hl
  have hhi := sqrt_high_eq _ _ _ _ _ hsq hs hu
  constructor
  · calc
      _ = (((centerNum row : Rat) / centerDen row) + (row.lowRoot : Rat) / sigmaScale) / 2 :=
        congrArg₂ (fun x y : Rat => (x + y) / 2) hcenter
          (hlo.trans (congrArg (fun s : Rat => (row.lowRoot : Rat) / s) hscale_eq))
      _ = _ := normalize_radius _ _ _ _ hd hscale
  · calc
      _ = (((centerNum row : Rat) / centerDen row) + ((row.highRoot + 1 : Nat) : Rat) / sigmaScale) / 2 :=
        congrArg₂ (fun x y : Rat => (x + y) / 2) hcenter
          (hhi.trans (congrArg (fun s : Rat => ((row.highRoot + 1 : Nat) : Rat) / s) hscale_eq))
      _ = _ := normalize_radius _ _ _ _ hd hscale

theorem sigma_eq (row : Row) (hl : 0 < radiusNum row row.lowRoot)
    (hu : 0 < radiusNum row (row.highRoot + 1))
    (hd : 0 < radiusDen row)
    (hrl : rloOf (endpoint row) = (radiusNum row row.lowRoot : Rat) / radiusDen row)
    (hrh : rhiOf (endpoint row) = (radiusNum row (row.highRoot + 1) : Rat) / radiusDen row) :
    (⌊cScaleQ / rhiOf (endpoint row) * roundScale⌋).natAbs = sigmaLow row ∧
    (⌈cScaleQ / rloOf (endpoint row) * roundScale⌉).natAbs = sigmaHigh row := by
  have intermediate (n : Nat) (hn : 0 < n) :
      cScaleQ / ((n : Rat) / radiusDen row) * roundScale =
        ((24233 * radiusDen row * sigmaScale : Nat) : Rat) / (20000 * n : Nat) := by
    have nd : (n : Rat) ≠ 0 := by positivity
    have dd : (radiusDen row : Rat) ≠ 0 := by positivity
    unfold cScaleQ roundScale sigmaScale
    push_cast
    field_simp
  rw [hrh, hrl, intermediate _ hu, intermediate _ hl]
  rw [rat_floor_div _ _ (by positivity), rat_ceil_div _ _ (by positivity)]
  exact ⟨Int.natAbs_natCast _, Int.natAbs_natCast _⟩

end Li2Lean.P0.CA.Frequency.NatCheck
end
