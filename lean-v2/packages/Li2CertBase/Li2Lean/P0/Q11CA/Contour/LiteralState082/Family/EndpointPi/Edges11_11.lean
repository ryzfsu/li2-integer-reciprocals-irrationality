/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EndpointPi.Coordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeEndpointPi082F02U : Rat := ((11749 : Rat) / 5000)
def q11EdgeEndpointPi082F02LogArgument : Rat := ((138039001 : Rat) / 25000000)
def q11EdgeEndpointPi082F02AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F02U_exact : q11EdgeEndpointPi082X + frequencyEdge 2 = q11EdgeEndpointPi082F02U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 2 + (5 : Int) * 5000) * (5000 : Int) = (11749 : Int) * 5000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X + frequencyEdge 2) = N3.frac (11749) (5000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082F02U = N3.frac (11749) (5000) := by simp only [q11EdgeEndpointPi082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11749 : Int) * 5000 = (11749 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X + frequencyEdge 2) = q11EdgeEndpointPi082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082F02LogArgument_exact : q11EdgeEndpointPi082F02U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082F02LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082F02U = N3.frac (11749) (5000) := by simp only [q11EdgeEndpointPi082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11749 : Int) * (11749 : Int) * (25000000 : Int) = (138039001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02U * q11EdgeEndpointPi082F02U) = N3.frac (138039001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02U ^ 2) = (q11EdgeEndpointPi082F02U * q11EdgeEndpointPi082F02U) := pow_two q11EdgeEndpointPi082F02U
  have hBridge8 : (q11EdgeEndpointPi082F02U ^ 2) = N3.frac (138039001) (25000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpointPi082Y ^ 2) = (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) := pow_two q11EdgeEndpointPi082Y
  have hBridge16 : (q11EdgeEndpointPi082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((138039001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (138039001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082F02U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (138039001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082F02LogArgument = N3.frac (138039001) (25000000) := by simp only [q11EdgeEndpointPi082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (138039001 : Int) * 25000000 = (138039001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082F02U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082F02AtanArgument_exact : q11EdgeEndpointPi082F02U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F02AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082F02U = N3.frac (11749) (5000) := by simp only [q11EdgeEndpointPi082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082F02U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082F02U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082F02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082F02U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082F02AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082F02LogK : Int := 3
def q11EdgeEndpointPi082F02LogDown : Rat := ((379438716715 : Rat) / 549755813888)
def q11EdgeEndpointPi082F02LogUp : Rat := ((758877433431 : Rat) / 1099511627776)
def q11EdgeEndpointPi082F02LogY : Rat := ((-170317097173 : Rat) / 929194530603)
theorem q11EdgeEndpointPi082F02LogK_exact : logRed q11EdgeEndpointPi082F02LogArgument = q11EdgeEndpointPi082F02LogK := by
  have hBridge1 : q11EdgeEndpointPi082F02LogArgument = N3.frac (138039001) (25000000) := by simp only [q11EdgeEndpointPi082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7961001 : Int) * 138039001 + (-43957145 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082F02LogArgument.num = (138039001 : Int) ∧ q11EdgeEndpointPi082F02LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (7961001) (-43957145) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 27 ≤ 138039001 := by decide +kernel
  have hInt6 : (138039001 : Nat) < 2 ^ (27 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 138039001 = 27 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (138039001 : Int) * 1 * (200000000 : Int) = (138039001 : Int) * 25000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F02LogArgument / pow2z (3 : Int)) = N3.frac (138039001) (200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (138039001 : Int) * 3 ≤ (4 : Int) * 200000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 200000000 ≤ (138039001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (27 : Int) - 24 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 138039001 : Int) - (Nat.log2 25000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082F02LogDown_exact : rdn (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK) = q11EdgeEndpointPi082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeEndpointPi082F02LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogArgument = N3.frac (138039001) (25000000) := by simp only [q11EdgeEndpointPi082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (138039001 : Int) * 1 * (200000000 : Int) = (138039001 : Int) * 25000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK) = N3.frac (138039001) (200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200000000 : Nat) := by decide +kernel
  have hInt17 : (758877433430 : Int) * 200000000 ≤ (138039001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (138039001 : Int) * 1099511627776 < ((758877433430 : Int)+1) * 200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK)) = N3.frac (758877433430) 1099511627776 := root129_rdn_cert (758877433430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F02LogDown = N3.frac (379438716715) (549755813888) := by simp only [q11EdgeEndpointPi082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (758877433430 : Int) * 549755813888 = (379438716715 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK)) = q11EdgeEndpointPi082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F02LogUp_exact : rup (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK) = q11EdgeEndpointPi082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeEndpointPi082F02LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogArgument = N3.frac (138039001) (25000000) := by simp only [q11EdgeEndpointPi082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (138039001 : Int) * 1 * (200000000 : Int) = (138039001 : Int) * 25000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK) = N3.frac (138039001) (200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200000000 : Nat) := by decide +kernel
  have hInt17 : ((758877433431 : Int)-1) * 200000000 < (138039001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (138039001 : Int) * 1099511627776 ≤ (758877433431 : Int) * 200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK)) = N3.frac (758877433431) 1099511627776 := root129_rup_cert (758877433431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F02LogUp = N3.frac (758877433431) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (758877433431 : Int) * 1099511627776 = (758877433431 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082F02LogArgument / pow2z q11EdgeEndpointPi082F02LogK)) = q11EdgeEndpointPi082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F02LogY_exact : logCoordinate q11EdgeEndpointPi082F02LogDown = q11EdgeEndpointPi082F02LogY := by
  have hBridge1 : q11EdgeEndpointPi082F02LogDown = N3.frac (379438716715) (549755813888) := by simp only [q11EdgeEndpointPi082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((379438716715 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-170317097173 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082F02LogDown - (1 : Rat)) = N3.frac (-170317097173) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((379438716715 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (929194530603 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082F02LogDown + (1 : Rat)) = N3.frac (929194530603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-170317097173 : Int) * 549755813888 * (929194530603 : Int) = (-170317097173 : Int) * 549755813888 * (929194530603 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082F02LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F02LogDown + (1 : Rat))) = N3.frac (-170317097173) (929194530603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082F02LogDown = ((q11EdgeEndpointPi082F02LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082F02LogDown = N3.frac (-170317097173) (929194530603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-170317097173 : Int) * 929194530603 = (-170317097173 : Int) * 929194530603 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082F02LogDown = q11EdgeEndpointPi082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082F02LogH0 : Rat := ((62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556 : Rat) / 61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955)
def q11EdgeEndpointPi082F02LogH1 : Rat := ((24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569 : Rat) / 71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995)
def q11EdgeEndpointPi082F02LogH2 : Rat := ((16927064035457185840575887179792659199479552713488831817544065542774847776 : Rat) / 82599866160122929771761185170864349102651674262169145420628305694353659555)
def q11EdgeEndpointPi082F02LogH3 : Rat := ((2806756867759265538477705714143357731431654584237 : Rat) / 19133571766264264276498152812287013082529561785279)
def q11EdgeEndpointPi082F02LogH4 : Rat := ((361425868704916987418780 : Rat) / 3165809077575941512993233)
def q11EdgeEndpointPi082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F02LogP1 : Rat := ((29007913589437124591929 : Rat) / 863402475702529503543609)
def q11EdgeEndpointPi082F02LogP2 : Rat := ((841459050812251005701797715555231094771941041 : Rat) / 745463835049257049733694265413779730488164744881)
def q11EdgeEndpointPi082F02LogP3 : Rat := ((24408971435011559880187363331645062932744120187094182801866372458089 : Rat) / 643635320728230621598139105227514408592090968276642691589311472943015529)
def q11EdgeEndpointPi082F02LogP4 : Rat := ((708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681 : Rat) / 555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161)
def q11EdgeEndpointPi082F02LogP5 : Rat := ((20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649 : Rat) / 479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049)
def q11EdgeEndpointPi082F02LogP6 : Rat := ((595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921 : Rat) / 414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841)
theorem q11EdgeEndpointPi082F02LogH6_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 6 0 = q11EdgeEndpointPi082F02LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082F02LogH5_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 5 1 = q11EdgeEndpointPi082F02LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29007913589437124591929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 863402475702529503543609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH6)) = q11EdgeEndpointPi082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 5 0 q11EdgeEndpointPi082F02LogH6 q11EdgeEndpointPi082F02LogH5 q11EdgeEndpointPi082F02LogH6_exact hBridge32
theorem q11EdgeEndpointPi082F02LogH4_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 4 2 = q11EdgeEndpointPi082F02LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH4 = N3.frac (361425868704916987418780) (3165809077575941512993233) := by simp only [q11EdgeEndpointPi082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9497427232727824538979699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29007913589437124591929 : Int) * (1 : Int) * (9497427232727824538979699 : Int) = (29007913589437124591929 : Int) * 863402475702529503543609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH5) = N3.frac (29007913589437124591929) (9497427232727824538979699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9497427232727824538979699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3165809077575941512993233 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9497427232727824538979699 + (29007913589437124591929 : Int) * 9) * (3165809077575941512993233 : Int) = (361425868704916987418780 : Int) * 9 * 9497427232727824538979699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH5)) = N3.frac (361425868704916987418780) (3165809077575941512993233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3165809077575941512993233 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3165809077575941512993233 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (361425868704916987418780 : Int) * 3165809077575941512993233 = (361425868704916987418780 : Int) * 3165809077575941512993233 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH5)) = q11EdgeEndpointPi082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 4 1 q11EdgeEndpointPi082F02LogH5 q11EdgeEndpointPi082F02LogH4 q11EdgeEndpointPi082F02LogH5_exact hBridge32
theorem q11EdgeEndpointPi082F02LogH3_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 3 3 = q11EdgeEndpointPi082F02LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH3 = N3.frac (2806756867759265538477705714143357731431654584237) (19133571766264264276498152812287013082529561785279) := by simp only [q11EdgeEndpointPi082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F02LogH4 = N3.frac (361425868704916987418780) (3165809077575941512993233) := by simp only [q11EdgeEndpointPi082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3165809077575941512993233 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2733367395180609182356878973183859011789937397897 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29007913589437124591929 : Int) * (361425868704916987418780 : Int) * (2733367395180609182356878973183859011789937397897 : Int) = (10484210368379479445832391565642674234531026620 : Int) * 863402475702529503543609 * 3165809077575941512993233 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH4) = N3.frac (10484210368379479445832391565642674234531026620) (2733367395180609182356878973183859011789937397897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2733367395180609182356878973183859011789937397897 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19133571766264264276498152812287013082529561785279 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2733367395180609182356878973183859011789937397897 + (10484210368379479445832391565642674234531026620 : Int) * 7) * (19133571766264264276498152812287013082529561785279 : Int) = (2806756867759265538477705714143357731431654584237 : Int) * 7 * 2733367395180609182356878973183859011789937397897 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH4)) = N3.frac (2806756867759265538477705714143357731431654584237) (19133571766264264276498152812287013082529561785279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19133571766264264276498152812287013082529561785279 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19133571766264264276498152812287013082529561785279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2806756867759265538477705714143357731431654584237 : Int) * 19133571766264264276498152812287013082529561785279 = (2806756867759265538477705714143357731431654584237 : Int) * 19133571766264264276498152812287013082529561785279 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH4)) = q11EdgeEndpointPi082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 3 2 q11EdgeEndpointPi082F02LogH4 q11EdgeEndpointPi082F02LogH3 q11EdgeEndpointPi082F02LogH4_exact hBridge32
theorem q11EdgeEndpointPi082F02LogH2_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 2 4 = q11EdgeEndpointPi082F02LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH2 = N3.frac (16927064035457185840575887179792659199479552713488831817544065542774847776) (82599866160122929771761185170864349102651674262169145420628305694353659555) := by simp only [q11EdgeEndpointPi082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F02LogH3 = N3.frac (2806756867759265538477705714143357731431654584237) (19133571766264264276498152812287013082529561785279) := by simp only [q11EdgeEndpointPi082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19133571766264264276498152812287013082529561785279 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16519973232024585954352237034172869820530334852433829084125661138870731911 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29007913589437124591929 : Int) * (2806756867759265538477705714143357731431654584237 : Int) * (16519973232024585954352237034172869820530334852433829084125661138870731911 : Int) = (81418160686519977244730029123957875789843572211000546683680880780823173 : Int) * 863402475702529503543609 * 19133571766264264276498152812287013082529561785279 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH3) = N3.frac (81418160686519977244730029123957875789843572211000546683680880780823173) (16519973232024585954352237034172869820530334852433829084125661138870731911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16519973232024585954352237034172869820530334852433829084125661138870731911 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82599866160122929771761185170864349102651674262169145420628305694353659555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16519973232024585954352237034172869820530334852433829084125661138870731911 + (81418160686519977244730029123957875789843572211000546683680880780823173 : Int) * 5) * (82599866160122929771761185170864349102651674262169145420628305694353659555 : Int) = (16927064035457185840575887179792659199479552713488831817544065542774847776 : Int) * 5 * 16519973232024585954352237034172869820530334852433829084125661138870731911 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH3)) = N3.frac (16927064035457185840575887179792659199479552713488831817544065542774847776) (82599866160122929771761185170864349102651674262169145420628305694353659555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82599866160122929771761185170864349102651674262169145420628305694353659555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82599866160122929771761185170864349102651674262169145420628305694353659555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16927064035457185840575887179792659199479552713488831817544065542774847776 : Int) * 82599866160122929771761185170864349102651674262169145420628305694353659555 = (16927064035457185840575887179792659199479552713488831817544065542774847776 : Int) * 82599866160122929771761185170864349102651674262169145420628305694353659555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH3)) = q11EdgeEndpointPi082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 2 3 q11EdgeEndpointPi082F02LogH3 q11EdgeEndpointPi082F02LogH2 q11EdgeEndpointPi082F02LogH3_exact hBridge32
theorem q11EdgeEndpointPi082F02LogH1_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 1 5 = q11EdgeEndpointPi082F02LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH1 = N3.frac (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569) (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995) := by simp only [q11EdgeEndpointPi082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F02LogH2 = N3.frac (16927064035457185840575887179792659199479552713488831817544065542774847776) (82599866160122929771761185170864349102651674262169145420628305694353659555) := by simp only [q11EdgeEndpointPi082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82599866160122929771761185170864349102651674262169145420628305694353659555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29007913589437124591929 : Int) * (16927064035457185840575887179792659199479552713488831817544065542774847776 : Int) * (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) = (491018810863410914931594939655950816528852787692656775368935317726708028602197913292409093199904 : Int) * 863402475702529503543609 * 82599866160122929771761185170864349102651674262169145420628305694353659555 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH2) = N3.frac (491018810863410914931594939655950816528852787692656775368935317726708028602197913292409093199904) (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 + (491018810863410914931594939655950816528852787692656775368935317726708028602197913292409093199904 : Int) * 3) * (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) = (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569 : Int) * 3 * 71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH2)) = N3.frac (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569) (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569 : Int) * 71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 = (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569 : Int) * 71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH2)) = q11EdgeEndpointPi082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 1 4 q11EdgeEndpointPi082F02LogH2 q11EdgeEndpointPi082F02LogH1 q11EdgeEndpointPi082F02LogH2_exact hBridge32
theorem q11EdgeEndpointPi082F02LogH0_exact : hsum (q11EdgeEndpointPi082F02LogY ^ 2) 0 6 = q11EdgeEndpointPi082F02LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge8 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F02LogH0 = N3.frac (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556) (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955) := by simp only [q11EdgeEndpointPi082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F02LogH1 = N3.frac (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569) (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995) := by simp only [q11EdgeEndpointPi082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29007913589437124591929 : Int) * (24263328455979319860074762706440994645718556782993794667925052191004634597016557116161492320544569 : Int) * (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) = (703828535243178998422199541502018292437700091379300418511127841386133517992925054290664222493902560356729852987182183601 : Int) * 863402475702529503543609 * 71316928935347726835429503300355131487569111985903413677668350619833779705243077608607249682033995 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH1) = N3.frac (703828535243178998422199541502018292437700091379300418511127841386133517992925054290664222493902560356729852987182183601) (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 + (703828535243178998422199541502018292437700091379300418511127841386133517992925054290664222493902560356729852987182183601 : Int) * 1) * (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) = (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556 : Int) * 1 * 61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH1)) = N3.frac (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556) (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556 : Int) * 61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 = (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556 : Int) * 61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F02LogY ^ 2) * q11EdgeEndpointPi082F02LogH1)) = q11EdgeEndpointPi082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 0 5 q11EdgeEndpointPi082F02LogH1 q11EdgeEndpointPi082F02LogH0 q11EdgeEndpointPi082F02LogH1_exact hBridge32
theorem q11EdgeEndpointPi082F02LogP0_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F02LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F02LogP1_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F02LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP1 = N3.frac (29007913589437124591929) (863402475702529503543609) := by simp only [q11EdgeEndpointPi082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge10 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29007913589437124591929 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 1 * 863402475702529503543609 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogP0 * (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29007913589437124591929 : Int) * 863402475702529503543609 = (29007913589437124591929 : Int) * 863402475702529503543609 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02LogP0 * (q11EdgeEndpointPi082F02LogY ^ 2)) = q11EdgeEndpointPi082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 0 q11EdgeEndpointPi082F02LogP0 q11EdgeEndpointPi082F02LogP1 q11EdgeEndpointPi082F02LogP0_exact hBridge19
theorem q11EdgeEndpointPi082F02LogP2_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F02LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP2 = N3.frac (841459050812251005701797715555231094771941041) (745463835049257049733694265413779730488164744881) := by simp only [q11EdgeEndpointPi082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02LogP1 = N3.frac (29007913589437124591929) (863402475702529503543609) := by simp only [q11EdgeEndpointPi082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge10 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge9.trans hBridge8
  have hInt11 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (745463835049257049733694265413779730488164744881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29007913589437124591929 : Int) * (29007913589437124591929 : Int) * (745463835049257049733694265413779730488164744881 : Int) = (841459050812251005701797715555231094771941041 : Int) * 863402475702529503543609 * 863402475702529503543609 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogP1 * (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (841459050812251005701797715555231094771941041) (745463835049257049733694265413779730488164744881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (745463835049257049733694265413779730488164744881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (745463835049257049733694265413779730488164744881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (841459050812251005701797715555231094771941041 : Int) * 745463835049257049733694265413779730488164744881 = (841459050812251005701797715555231094771941041 : Int) * 745463835049257049733694265413779730488164744881 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02LogP1 * (q11EdgeEndpointPi082F02LogY ^ 2)) = q11EdgeEndpointPi082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 1 q11EdgeEndpointPi082F02LogP1 q11EdgeEndpointPi082F02LogP2 q11EdgeEndpointPi082F02LogP1_exact hBridge19
theorem q11EdgeEndpointPi082F02LogP3_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F02LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP3 = N3.frac (24408971435011559880187363331645062932744120187094182801866372458089) (643635320728230621598139105227514408592090968276642691589311472943015529) := by simp only [q11EdgeEndpointPi082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02LogP2 = N3.frac (841459050812251005701797715555231094771941041) (745463835049257049733694265413779730488164744881) := by simp only [q11EdgeEndpointPi082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge10 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge9.trans hBridge8
  have hInt11 : (745463835049257049733694265413779730488164744881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (643635320728230621598139105227514408592090968276642691589311472943015529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (841459050812251005701797715555231094771941041 : Int) * (29007913589437124591929 : Int) * (643635320728230621598139105227514408592090968276642691589311472943015529 : Int) = (24408971435011559880187363331645062932744120187094182801866372458089 : Int) * 745463835049257049733694265413779730488164744881 * 863402475702529503543609 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogP2 * (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (24408971435011559880187363331645062932744120187094182801866372458089) (643635320728230621598139105227514408592090968276642691589311472943015529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (643635320728230621598139105227514408592090968276642691589311472943015529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (643635320728230621598139105227514408592090968276642691589311472943015529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24408971435011559880187363331645062932744120187094182801866372458089 : Int) * 643635320728230621598139105227514408592090968276642691589311472943015529 = (24408971435011559880187363331645062932744120187094182801866372458089 : Int) * 643635320728230621598139105227514408592090968276642691589311472943015529 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02LogP2 * (q11EdgeEndpointPi082F02LogY ^ 2)) = q11EdgeEndpointPi082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 2 q11EdgeEndpointPi082F02LogP2 q11EdgeEndpointPi082F02LogP3 q11EdgeEndpointPi082F02LogP2_exact hBridge19
theorem q11EdgeEndpointPi082F02LogP4_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F02LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP4 = N3.frac (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681) (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161) := by simp only [q11EdgeEndpointPi082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02LogP3 = N3.frac (24408971435011559880187363331645062932744120187094182801866372458089) (643635320728230621598139105227514408592090968276642691589311472943015529) := by simp only [q11EdgeEndpointPi082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge10 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge9.trans hBridge8
  have hInt11 : (643635320728230621598139105227514408592090968276642691589311472943015529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24408971435011559880187363331645062932744120187094182801866372458089 : Int) * (29007913589437124591929 : Int) * (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 : Int) = (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681 : Int) * 643635320728230621598139105227514408592090968276642691589311472943015529 * 863402475702529503543609 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogP3 * (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681) (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681 : Int) * 555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 = (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681 : Int) * 555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02LogP3 * (q11EdgeEndpointPi082F02LogY ^ 2)) = q11EdgeEndpointPi082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 3 q11EdgeEndpointPi082F02LogP3 q11EdgeEndpointPi082F02LogP4 q11EdgeEndpointPi082F02LogP3_exact hBridge19
theorem q11EdgeEndpointPi082F02LogP5_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F02LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP5 = N3.frac (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649) (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049) := by simp only [q11EdgeEndpointPi082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02LogP4 = N3.frac (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681) (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161) := by simp only [q11EdgeEndpointPi082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge10 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge9.trans hBridge8
  have hInt11 : (555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (708053334193854419898510274310131784099916163061801865230067315978690803991750678780163681 : Int) * (29007913589437124591929 : Int) * (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 : Int) = (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649 : Int) * 555716329366345923392957168574195829773265807682364262423389745089613867833062942404731815704161 * 863402475702529503543609 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogP4 * (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649) (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649 : Int) * 479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 = (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649 : Int) * 479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02LogP4 * (q11EdgeEndpointPi082F02LogY ^ 2)) = q11EdgeEndpointPi082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 4 q11EdgeEndpointPi082F02LogP4 q11EdgeEndpointPi082F02LogP5 q11EdgeEndpointPi082F02LogP4_exact hBridge19
theorem q11EdgeEndpointPi082F02LogP6_exact : (q11EdgeEndpointPi082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F02LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082F02LogP6 = N3.frac (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921) (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841) := by simp only [q11EdgeEndpointPi082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02LogP5 = N3.frac (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649) (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049) := by simp only [q11EdgeEndpointPi082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge10 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge9.trans hBridge8
  have hInt11 : (479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20539149935008175512035164662494758701625602408356070756574317870109166036740025477841642925468248917556951530649 : Int) * (29007913589437124591929 : Int) * (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 : Int) = (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921 : Int) * 479806854563225368944455321493793114969355455552562369413104403393659637806209028272117202364393855591100679965106257049 * 863402475702529503543609 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02LogP5 * (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921) (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921 : Int) * 414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 = (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921 : Int) * 414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02LogP5 * (q11EdgeEndpointPi082F02LogY ^ 2)) = q11EdgeEndpointPi082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02LogY ^ 2) 5 q11EdgeEndpointPi082F02LogP5 q11EdgeEndpointPi082F02LogP6 q11EdgeEndpointPi082F02LogP5_exact hBridge19
def q11EdgeEndpointPi082F02LogPositive : QI := ⟨((1878692017081 : Rat) / 1099511627776), ((1878692018283 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082F02LogPositive_exact : logPos q11EdgeEndpointPi082F02LogArgument q11EdgeEndpointPi082F02LogK = q11EdgeEndpointPi082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082F02LogArgument q11EdgeEndpointPi082F02LogK q11EdgeEndpointPi082F02LogDown q11EdgeEndpointPi082F02LogUp q11EdgeEndpointPi082F02LogY q11EdgeEndpointPi082F02LogH0 q11EdgeEndpointPi082F02LogP6 q11EdgeEndpointPi082F02LogPositive
    q11EdgeEndpointPi082F02LogDown_exact q11EdgeEndpointPi082F02LogUp_exact q11EdgeEndpointPi082F02LogY_exact q11EdgeEndpointPi082F02LogH0_exact q11EdgeEndpointPi082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02LogDown = N3.frac (379438716715) (549755813888) := by simp only [q11EdgeEndpointPi082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F02LogUp = N3.frac (758877433431) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F02LogY = N3.frac (-170317097173) (929194530603) := by simp only [q11EdgeEndpointPi082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F02LogH0 = N3.frac (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556) (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955) := by simp only [q11EdgeEndpointPi082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082F02LogP6 = N3.frac (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921) (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841) := by simp only [q11EdgeEndpointPi082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (379438716715 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (929194530603 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-170317097173 : Int) * 1 < (0 : Int) * 929194530603 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082F02LogY) = N3.frac (170317097173) (929194530603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-170317097173) (929194530603))
  have hInt18 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-170317097173 : Int) * (62279041537523768012960632466538801380171650220624804493192859610239120369789750349212371859257780694547983781842485171556 : Int) * (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) = (-10607185569387738922460525163227027705641641466045921715641255287266843169787524603806214221967018114209652385083294579943714827611188 : Int) * 929194530603 * 61575213002280589014538432925036783087733950129245504074681731768852986851796825294921707636763878134191253928855302987955 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0) = N3.frac (-10607185569387738922460525163227027705641641466045921715641255287266843169787524603806214221967018114209652385083294579943714827611188) (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-10607185569387738922460525163227027705641641466045921715641255287266843169787524603806214221967018114209652385083294579943714827611188 : Int) * (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) = (-21214371138775477844921050326454055411283282932091843431282510574533686339575049207612428443934036228419304770166589159887429655222376 : Int) * 1 * 57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) = N3.frac (-21214371138775477844921050326454055411283282932091843431282510574533686339575049207612428443934036228419304770166589159887429655222376) (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384934097334287840575036748629563911522118551597782445972890490587676591530535512446567077743575964001119813945293485838262439614540353027595832340465084123 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (170317097173 : Int) * (595797886515210288795570881651011491563552650900212605371969113481942613383541259949381302066238723359113073056660755490713176061531921 : Int) * (384934097334287840575036748629563911522118551597782445972890490587676591530535512446567077743575964001119813945293485838262439614540353027595832340465084123 : Int) = (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * 929194530603 * 414266426088932298862554187028461883803767156984997372198195220921247645867031935701070927005812437376934315580831167336963601916975663935149841 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) = N3.frac (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333) (384934097334287840575036748629563911522118551597782445972890490587676591530535512446567077743575964001119813945293485838262439614540353027595832340465084123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (929194530603 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-170317097173 : Int) * (-170317097173 : Int) * (863402475702529503543609 : Int) = (29007913589437124591929 : Int) * 929194530603 * 929194530603 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) = N3.frac (29007913589437124591929) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082F02LogY ^ 2) = (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogY) := pow_two q11EdgeEndpointPi082F02LogY
  have hBridge39 : (q11EdgeEndpointPi082F02LogY ^ 2) = N3.frac (29007913589437124591929) (863402475702529503543609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 863402475702529503543609 - (29007913589437124591929 : Int) * 1) * (863402475702529503543609 : Int) = (834394562113092378951680 : Int) * 1 * 863402475702529503543609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2)) = N3.frac (834394562113092378951680) (863402475702529503543609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (384934097334287840575036748629563911522118551597782445972890490587676591530535512446567077743575964001119813945293485838262439614540353027595832340465084123 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (863402475702529503543609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (372001385942633108784953673833228988223944008620474987587819153585363874635138543775818579347689872477369698060758745574144119028409381694461059621936168960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (834394562113092378951680 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * 863402475702529503543609 * (372001385942633108784953673833228988223944008620474987587819153585363874635138543775818579347689872477369698060758745574144119028409381694461059621936168960 : Int) = (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * 384934097334287840575036748629563911522118551597782445972890490587676591530535512446567077743575964001119813945293485838262439614540353027595832340465084123 * (834394562113092378951680 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))) = N3.frac (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333) (372001385942633108784953673833228988223944008620474987587819153585363874635138543775818579347689872477369698060758745574144119028409381694461059621936168960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (372001385942633108784953673833228988223944008620474987587819153585363874635138543775818579347689872477369698060758745574144119028409381694461059621936168960 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * (186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 : Int) = (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * 1 * 372001385942633108784953673833228988223944008620474987587819153585363874635138543775818579347689872477369698060758745574144119028409381694461059621936168960 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2)))) = N3.frac (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333) (186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeEndpointPi082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeEndpointPi082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpointPi082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpointPi082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((758877433431 : Int) * 549755813888 - (379438716715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082F02LogUp - q11EdgeEndpointPi082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (758877433430 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (379438716715 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (758877433430 : Int) = (1 : Int) * 1099511627776 * (379438716715 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F02LogUp - q11EdgeEndpointPi082F02LogDown) / q11EdgeEndpointPi082F02LogDown) = N3.frac (1) (758877433430) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2864410671758274937644143288515863209324368866377657404426207482607301834690566787073803060977212018075746675067842340920909716518752239047350159088908500992 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-21214371138775477844921050326454055411283282932091843431282510574533686339575049207612428443934036228419304770166589159887429655222376 : Int) * 186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 - (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * 57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865) * (2864410671758274937644143288515863209324368866377657404426207482607301834690566787073803060977212018075746675067842340920909716518752239047350159088908500992 : Int) = (-1062069356573299709777513089407991768554471465724313068598370223904195615888716157304699917414788062433810242852984451150354655091508793646756180585384261229 : Int) * 57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 * 186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) = N3.frac (-1062069356573299709777513089407991768554471465724313068598370223904195615888716157304699917414788062433810242852984451150354655091508793646756180585384261229) (2864410671758274937644143288515863209324368866377657404426207482607301834690566787073803060977212018075746675067842340920909716518752239047350159088908500992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2864410671758274937644143288515863209324368866377657404426207482607301834690566787073803060977212018075746675067842340920909716518752239047350159088908500992 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1062069356573299709777513089407991768554471465724313068598370223904195615888716157304699917414788062433810242852984451150354655091508793646756180585384261229 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2864410671758274937644143288515863209324368866377657404426207482607301834690566787073803060977212018075746675067842340920909716518752239047350159088908500992) * (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 : Int) = (2333786576610518452637558199220665799164787898863810615186835379590710110217199459585602200259119145546697790785920208680125561326888073453882790984197011674807140294218671 : Int) * 2864410671758274937644143288515863209324368866377657404426207482607301834690566787073803060977212018075746675067842340920909716518752239047350159088908500992 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogK : Rat) * L2.lo)) = N3.frac (2333786576610518452637558199220665799164787898863810615186835379590710110217199459585602200259119145546697790785920208680125561326888073453882790984197011674807140294218671) (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-21214371138775477844921050326454055411283282932091843431282510574533686339575049207612428443934036228419304770166589159887429655222376 : Int) * 186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 + (101474566533079097099324638982164606882369266548473256235497165311258684464454167089653628285244846328969526238885938027807389306343389616198359333 : Int) * 57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865) * (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 : Int) = (-5310346767239415302793384493743964439519007868736698294526969659254414621509743378997557855267281556241344879603615214963338819175206015056898902032373968863 : Int) * 57215351142433854277862397524482753947716076757291287341222015607578504013469881807040373167178012168845737639450682817000189587886865 * 186000692971316554392476836916614494111972004310237493793909576792681937317569271887909289673844936238684849030379372787072059514204690847230529810968084480 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) = N3.frac (-5310346767239415302793384493743964439519007868736698294526969659254414621509743378997557855267281556241344879603615214963338819175206015056898902032373968863) (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (758877433430 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5310346767239415302793384493743964439519007868736698294526969659254414621509743378997557855267281556241344879603615214963338819175206015056898902032373968863 : Int) * 758877433430 + (1 : Int) * 14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960) * (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 : Int) = (-5310346767220542619632866633240925819807842061055050516461101488348075753052034483420690689634598769529946568982778161019241263557627649583175473967890100191 : Int) * 14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 * 758877433430 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogUp - q11EdgeEndpointPi082F02LogDown) / q11EdgeEndpointPi082F02LogDown)) = N3.frac (-5310346767220542619632866633240925819807842061055050516461101488348075753052034483420690689634598769529946568982778161019241263557627649583175473967890100191) (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5310346767220542619632866633240925819807842061055050516461101488348075753052034483420690689634598769529946568982778161019241263557627649583175473967890100191 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960) * (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 : Int) = (2333786578102633085177084659284162116744932534721798283669674502760472453381446916645645385012508508305831290999238296735132371708389648329182156476713766734975430660041809 : Int) * 14322053358791374688220716442579316046621844331888287022131037413036509173452833935369015304886060090378733375339211704604548582593761195236750795444542504960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogUp - q11EdgeEndpointPi082F02LogDown) / q11EdgeEndpointPi082F02LogDown)) + ((q11EdgeEndpointPi082F02LogK : Rat) * L2.hi)) = N3.frac (2333786578102633085177084659284162116744932534721798283669674502760472453381446916645645385012508508305831290999238296735132371708389648329182156476713766734975430660041809) (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1878692017081 : Int) * 1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 ≤ (2333786576610518452637558199220665799164787898863810615186835379590710110217199459585602200259119145546697790785920208680125561326888073453882790984197011674807140294218671 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2333786576610518452637558199220665799164787898863810615186835379590710110217199459585602200259119145546697790785920208680125561326888073453882790984197011674807140294218671 : Int) * 1099511627776 < ((1878692017081 : Int)+1) * 1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogK : Rat) * L2.lo))) = N3.frac (1878692017081) 1099511627776 := root129_rdn_cert (1878692017081 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1878692018283 : Int)-1) * 1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 < (2333786578102633085177084659284162116744932534721798283669674502760472453381446916645645385012508508305831290999238296735132371708389648329182156476713766734975430660041809 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2333786578102633085177084659284162116744932534721798283669674502760472453381446916645645385012508508305831290999238296735132371708389648329182156476713766734975430660041809 : Int) * 1099511627776 ≤ (1878692018283 : Int) * 1365857444647920101949760097749644856130775864781216337407211056998873631806643861328984766472440728223679864438935442409949167498947257541346625847296000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogUp - q11EdgeEndpointPi082F02LogDown) / q11EdgeEndpointPi082F02LogDown)) + ((q11EdgeEndpointPi082F02LogK : Rat) * L2.hi))) = N3.frac (1878692018283) 1099511627776 := root129_rup_cert (1878692018283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082F02LogPositive.lo = N3.frac (1878692017081) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082F02LogPositive.hi = N3.frac (1878692018283) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1878692017081 : Int) * 1099511627776 = (1878692017081 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1878692018283 : Int) * 1099511627776 = (1878692018283 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F02LogY * q11EdgeEndpointPi082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F02LogY) * q11EdgeEndpointPi082F02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F02LogY ^ 2))))) + ((q11EdgeEndpointPi082F02LogUp - q11EdgeEndpointPi082F02LogDown) / q11EdgeEndpointPi082F02LogDown)) + ((q11EdgeEndpointPi082F02LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082F02LogValue : QI := ⟨((1878692017081 : Rat) / 1099511627776), ((1878692018283 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082F02LogValue_exact : logI q11EdgeEndpointPi082F02LogArgument = q11EdgeEndpointPi082F02LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082F02LogArgument q11EdgeEndpointPi082F02LogK q11EdgeEndpointPi082F02LogPositive q11EdgeEndpointPi082F02LogValue q11EdgeEndpointPi082F02LogK_exact q11EdgeEndpointPi082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02LogArgument = N3.frac (138039001) (25000000) := by simp only [q11EdgeEndpointPi082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (138039001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F02LogPositive.lo = N3.frac (1878692017081) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F02LogPositive.hi = N3.frac (1878692018283) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F02LogValue.lo = N3.frac (1878692017081) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F02LogValue.hi = N3.frac (1878692018283) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1878692017081 : Int) * 1099511627776 = (1878692017081 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F02LogPositive.lo = q11EdgeEndpointPi082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1878692018283 : Int) * 1099511627776 = (1878692018283 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F02LogPositive.hi = q11EdgeEndpointPi082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082F02AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082F02AtanArgument = q11EdgeEndpointPi082F02AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F02AtanArgument = q11EdgeEndpointPi082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F02AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082F02AtanMagnitude = q11EdgeEndpointPi082F02AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082F02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F02AtanMagnitude = q11EdgeEndpointPi082F02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F02AtanIndex_exact : atIdx q11EdgeEndpointPi082F02AtanReduced = q11EdgeEndpointPi082F02AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (0 : Int) * 8 < (1 : Int) * 1 := by decide +kernel
  have hBridge13 : q11EdgeEndpointPi082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082F02AtanIndex]
theorem q11EdgeEndpointPi082F02AtanRatio_exact : (q11EdgeEndpointPi082F02AtanReduced - (q11EdgeEndpointPi082F02AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082F02AtanReduced * ((q11EdgeEndpointPi082F02AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082F02AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F02AtanReduced - ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F02AtanReduced * ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082F02AtanReduced * ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F02AtanReduced - ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F02AtanReduced * ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082F02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F02AtanReduced - ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F02AtanReduced * ((q11EdgeEndpointPi082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082F02AtanDown_exact : rdn q11EdgeEndpointPi082F02AtanRatio = q11EdgeEndpointPi082F02AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082F02AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082F02AtanRatio) = q11EdgeEndpointPi082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082F02AtanUp_exact : rup q11EdgeEndpointPi082F02AtanRatio = q11EdgeEndpointPi082F02AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082F02AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082F02AtanRatio) = q11EdgeEndpointPi082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082F02AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082F02AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082F02AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082F02AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F02AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F02AtanH6_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082F02AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082F02AtanH5_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082F02AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH6)) = q11EdgeEndpointPi082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F02AtanDown ^ 2) 5 0 q11EdgeEndpointPi082F02AtanH6 q11EdgeEndpointPi082F02AtanH5 q11EdgeEndpointPi082F02AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082F02AtanH4_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082F02AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH5)) = q11EdgeEndpointPi082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F02AtanDown ^ 2) 4 1 q11EdgeEndpointPi082F02AtanH5 q11EdgeEndpointPi082F02AtanH4 q11EdgeEndpointPi082F02AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082F02AtanH3_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082F02AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH4)) = q11EdgeEndpointPi082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F02AtanDown ^ 2) 3 2 q11EdgeEndpointPi082F02AtanH4 q11EdgeEndpointPi082F02AtanH3 q11EdgeEndpointPi082F02AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082F02AtanH2_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082F02AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH3)) = q11EdgeEndpointPi082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F02AtanDown ^ 2) 2 3 q11EdgeEndpointPi082F02AtanH3 q11EdgeEndpointPi082F02AtanH2 q11EdgeEndpointPi082F02AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082F02AtanH1_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082F02AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH2)) = q11EdgeEndpointPi082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F02AtanDown ^ 2) 1 4 q11EdgeEndpointPi082F02AtanH2 q11EdgeEndpointPi082F02AtanH1 q11EdgeEndpointPi082F02AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082F02AtanH0_exact : hsum (-q11EdgeEndpointPi082F02AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082F02AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F02AtanDown ^ 2)) * q11EdgeEndpointPi082F02AtanH1)) = q11EdgeEndpointPi082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F02AtanDown ^ 2) 0 5 q11EdgeEndpointPi082F02AtanH1 q11EdgeEndpointPi082F02AtanH0 q11EdgeEndpointPi082F02AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082F02AtanP0_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F02AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F02AtanP1_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F02AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02AtanP0 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02AtanP0 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = q11EdgeEndpointPi082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02AtanDown ^ 2) 0 q11EdgeEndpointPi082F02AtanP0 q11EdgeEndpointPi082F02AtanP1 q11EdgeEndpointPi082F02AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082F02AtanP2_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F02AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02AtanP1 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02AtanP1 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = q11EdgeEndpointPi082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02AtanDown ^ 2) 1 q11EdgeEndpointPi082F02AtanP1 q11EdgeEndpointPi082F02AtanP2 q11EdgeEndpointPi082F02AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082F02AtanP3_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F02AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02AtanP2 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02AtanP2 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = q11EdgeEndpointPi082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02AtanDown ^ 2) 2 q11EdgeEndpointPi082F02AtanP2 q11EdgeEndpointPi082F02AtanP3 q11EdgeEndpointPi082F02AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082F02AtanP4_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F02AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02AtanP3 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02AtanP3 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = q11EdgeEndpointPi082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02AtanDown ^ 2) 3 q11EdgeEndpointPi082F02AtanP3 q11EdgeEndpointPi082F02AtanP4 q11EdgeEndpointPi082F02AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082F02AtanP5_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F02AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02AtanP4 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02AtanP4 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = q11EdgeEndpointPi082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02AtanDown ^ 2) 4 q11EdgeEndpointPi082F02AtanP4 q11EdgeEndpointPi082F02AtanP5 q11EdgeEndpointPi082F02AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082F02AtanP6_exact : (q11EdgeEndpointPi082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F02AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082F02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanDown) := pow_two q11EdgeEndpointPi082F02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F02AtanP5 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F02AtanP5 * (q11EdgeEndpointPi082F02AtanDown ^ 2)) = q11EdgeEndpointPi082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F02AtanDown ^ 2) 5 q11EdgeEndpointPi082F02AtanP5 q11EdgeEndpointPi082F02AtanP6 q11EdgeEndpointPi082F02AtanP5_exact hBridge19
def q11EdgeEndpointPi082F02AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F02AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F02AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F02AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082F02AtanSeries_exact : atser q11EdgeEndpointPi082F02AtanRatio = q11EdgeEndpointPi082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082F02AtanRatio q11EdgeEndpointPi082F02AtanDown q11EdgeEndpointPi082F02AtanUp q11EdgeEndpointPi082F02AtanH0 q11EdgeEndpointPi082F02AtanP6 q11EdgeEndpointPi082F02AtanSeries
    q11EdgeEndpointPi082F02AtanDown_exact q11EdgeEndpointPi082F02AtanUp_exact q11EdgeEndpointPi082F02AtanH0_exact q11EdgeEndpointPi082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanH0) - ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanH0) + ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082F02AtanUp - q11EdgeEndpointPi082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanH0) + ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F02AtanUp - q11EdgeEndpointPi082F02AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082F02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082F02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanH0) - ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanH0) + ((q11EdgeEndpointPi082F02AtanDown * q11EdgeEndpointPi082F02AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F02AtanUp - q11EdgeEndpointPi082F02AtanDown)) = q11EdgeEndpointPi082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082F02AtanShifted_exact : atanS q11EdgeEndpointPi082F02AtanReduced = q11EdgeEndpointPi082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082F02AtanReduced q11EdgeEndpointPi082F02AtanRatio q11EdgeEndpointPi082F02AtanIndex q11EdgeEndpointPi082F02AtanSeries q11EdgeEndpointPi082F02AtanShifted
    q11EdgeEndpointPi082F02AtanIndex_exact q11EdgeEndpointPi082F02AtanRatio_exact q11EdgeEndpointPi082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082F02AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082F02AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082F02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082F02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082F02AtanSeries.lo) = q11EdgeEndpointPi082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082F02AtanSeries.hi) = q11EdgeEndpointPi082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082F02AtanPositive_exact : atanP q11EdgeEndpointPi082F02AtanMagnitude = q11EdgeEndpointPi082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082F02AtanMagnitude q11EdgeEndpointPi082F02AtanReduced q11EdgeEndpointPi082F02AtanShifted q11EdgeEndpointPi082F02AtanPositive
    q11EdgeEndpointPi082F02AtanReduced_exact q11EdgeEndpointPi082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082F02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F02AtanShifted.lo = q11EdgeEndpointPi082F02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F02AtanShifted.hi = q11EdgeEndpointPi082F02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082F02AtanValue_exact : atanI q11EdgeEndpointPi082F02AtanArgument = q11EdgeEndpointPi082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082F02AtanArgument q11EdgeEndpointPi082F02AtanMagnitude q11EdgeEndpointPi082F02AtanPositive q11EdgeEndpointPi082F02AtanValue
    q11EdgeEndpointPi082F02AtanMagnitude_exact q11EdgeEndpointPi082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082F02AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082F02AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082F02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082F02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082F02AtanPositive.lo) = q11EdgeEndpointPi082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082F02AtanPositive.hi) = q11EdgeEndpointPi082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082F02 : EV := ⟨⟨((-23522323255 : Rat) / 68719476736), ((-376357170667 : Rat) / 1099511627776)⟩, ⟨((1878692017081 : Rat) / 2199023255552), ((1878692018283 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082F02AtU_exact : edge q11EdgeEndpointPi082F02U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F02 := by
  refine q11Edge082_exact q11EdgeEndpointPi082F02U q11EdgeEndpointPi082Y q11EdgeEndpointPi082F02LogArgument q11EdgeEndpointPi082F02AtanArgument q11EdgeEndpointPi082F02LogValue q11EdgeEndpointPi082F02AtanValue q11EdgeEndpointPi082F02
    q11EdgeEndpointPi082F02LogArgument_exact q11EdgeEndpointPi082F02AtanArgument_exact q11EdgeEndpointPi082F02LogValue_exact q11EdgeEndpointPi082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F02U = N3.frac (11749) (5000) := by simp only [q11EdgeEndpointPi082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (5000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5000 ≤ (11749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpointPi082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082F02LogValue.lo = N3.frac (1878692017081) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082F02LogValue.hi = N3.frac (1878692018283) (1099511627776) := by simp only [q11EdgeEndpointPi082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1878692017081 : Int) * (2199023255552 : Int) = (1878692017081 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) = N3.frac (1878692017081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1878692018283 : Int) * (2199023255552 : Int) = (1878692018283 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) = N3.frac (1878692018283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082F02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082F02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1878692017081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-320331238471 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) - (1 : Rat)) = N3.frac (-320331238471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11749 : Int) * (-320331238471 : Int) * (10995116277760000 : Int) = (-3763571720795779 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) - (1 : Rat))) = N3.frac (-3763571720795779) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3763571720795779 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (-3763571720795779 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.lo)) = N3.frac (-3763571720795779) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1878692018283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-320331237269 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) - (1 : Rat)) = N3.frac (-320331237269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11749 : Int) * (-320331237269 : Int) * (10995116277760000 : Int) = (-3763571706673481 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) - (1 : Rat))) = N3.frac (-3763571706673481) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3763571706673481 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (-3763571706673481 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.hi)) = N3.frac (-3763571706673481) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (-376357172080 : Int) * 10995116277760000 ≤ (-3763571720795779 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3763571720795779 : Int) * 1099511627776 < ((-376357172080 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.lo))) = N3.frac (-376357172080) 1099511627776 := root129_rdn_cert (-376357172080 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((-376357170667 : Int)-1) * 10995116277760000 < (-3763571706673481 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-3763571706673481 : Int) * 1099511627776 ≤ (-376357170667 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.hi))) = N3.frac (-376357170667) 1099511627776 := root129_rup_cert (-376357170667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082F02.g.lo = N3.frac (-23522323255) (68719476736) := by simp only [q11EdgeEndpointPi082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-376357172080 : Int) * 68719476736 = (-23522323255 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.lo))) = q11EdgeEndpointPi082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082F02.g.hi = N3.frac (-376357170667) (1099511627776) := by simp only [q11EdgeEndpointPi082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-376357170667 : Int) * 1099511627776 = (-376357170667 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F02AtanValue.hi))) = q11EdgeEndpointPi082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082F02.l.lo = N3.frac (1878692017081) (2199023255552) := by simp only [q11EdgeEndpointPi082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1878692017081 : Int) * 2199023255552 = (1878692017081 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.lo) = q11EdgeEndpointPi082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082F02.l.hi = N3.frac (1878692018283) (2199023255552) := by simp only [q11EdgeEndpointPi082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1878692018283 : Int) * 2199023255552 = (1878692018283 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F02LogValue.hi) = q11EdgeEndpointPi082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082F02.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082F02AtanValue.lo = q11EdgeEndpointPi082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082F02.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082F02AtanValue.hi = q11EdgeEndpointPi082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082F02_exact : edge (q11EdgeEndpointPi082X + frequencyEdge 2) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F02 := by
  rw [q11EdgeEndpointPi082F02U_exact]
  exact q11EdgeEndpointPi082F02AtU_exact

end Li2Lean.P0.Q11Data
end
