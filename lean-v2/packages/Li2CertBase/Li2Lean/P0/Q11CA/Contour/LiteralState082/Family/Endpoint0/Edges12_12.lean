/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Endpoint0.Coordinates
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

def q11EdgeEndpoint0082F03U : Rat := ((7383 : Rat) / 1250)
def q11EdgeEndpoint0082F03LogArgument : Rat := ((54508689 : Rat) / 1562500)
def q11EdgeEndpoint0082F03AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F03U_exact : q11EdgeEndpoint0082X + frequencyEdge 3 = q11EdgeEndpoint0082F03U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 2 + (7 : Int) * 625) * (1250 : Int) = (7383 : Int) * 625 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X + frequencyEdge 3) = N3.frac (7383) (1250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082F03U = N3.frac (7383) (1250) := by simp only [q11EdgeEndpoint0082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7383 : Int) * 1250 = (7383 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X + frequencyEdge 3) = q11EdgeEndpoint0082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082F03LogArgument_exact : q11EdgeEndpoint0082F03U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082F03LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082F03U = N3.frac (7383) (1250) := by simp only [q11EdgeEndpoint0082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7383 : Int) * (7383 : Int) * (1562500 : Int) = (54508689 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03U * q11EdgeEndpoint0082F03U) = N3.frac (54508689) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03U ^ 2) = (q11EdgeEndpoint0082F03U * q11EdgeEndpoint0082F03U) := pow_two q11EdgeEndpoint0082F03U
  have hBridge8 : (q11EdgeEndpoint0082F03U ^ 2) = N3.frac (54508689) (1562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((54508689 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (54508689 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082F03U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (54508689) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082F03LogArgument = N3.frac (54508689) (1562500) := by simp only [q11EdgeEndpoint0082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54508689 : Int) * 1562500 = (54508689 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082F03U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082F03AtanArgument_exact : q11EdgeEndpoint0082F03U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F03AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082F03U = N3.frac (7383) (1250) := by simp only [q11EdgeEndpoint0082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082F03U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082F03U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082F03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082F03U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082F03AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082F03LogK : Int := 5
def q11EdgeEndpoint0082F03LogDown : Rat := ((599329373703 : Rat) / 549755813888)
def q11EdgeEndpoint0082F03LogUp : Rat := ((1198658747407 : Rat) / 1099511627776)
def q11EdgeEndpoint0082F03LogY : Rat := ((49573559815 : Rat) / 1149085187591)
theorem q11EdgeEndpoint0082F03LogK_exact : logRed q11EdgeEndpoint0082F03LogArgument = q11EdgeEndpoint0082F03LogK := by
  have hBridge1 : q11EdgeEndpoint0082F03LogArgument = N3.frac (54508689) (1562500) := by simp only [q11EdgeEndpoint0082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (581209 : Int) * 54508689 + (-20275802 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082F03LogArgument.num = (54508689 : Int) ∧ q11EdgeEndpoint0082F03LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (581209) (-20275802) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 25 ≤ 54508689 := by decide +kernel
  have hInt6 : (54508689 : Nat) < 2 ^ (25 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 54508689 = 25 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 20 ≤ 1562500 := by decide +kernel
  have hInt9 : (1562500 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1562500 = 20 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54508689 : Int) * 1 * (50000000 : Int) = (54508689 : Int) * 1562500 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F03LogArgument / pow2z (5 : Int)) = N3.frac (54508689) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (54508689 : Int) * 3 ≤ (4 : Int) * 50000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (50000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 50000000 ≤ (54508689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (25 : Int) - 20 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54508689 : Int) - (Nat.log2 1562500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082F03LogDown_exact : rdn (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK) = q11EdgeEndpoint0082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeEndpoint0082F03LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogArgument = N3.frac (54508689) (1562500) := by simp only [q11EdgeEndpoint0082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54508689 : Int) * 1 * (50000000 : Int) = (54508689 : Int) * 1562500 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK) = N3.frac (54508689) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : (1198658747406 : Int) * 50000000 ≤ (54508689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54508689 : Int) * 1099511627776 < ((1198658747406 : Int)+1) * 50000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK)) = N3.frac (1198658747406) 1099511627776 := root129_rdn_cert (1198658747406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F03LogDown = N3.frac (599329373703) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1198658747406 : Int) * 549755813888 = (599329373703 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK)) = q11EdgeEndpoint0082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F03LogUp_exact : rup (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK) = q11EdgeEndpoint0082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeEndpoint0082F03LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogArgument = N3.frac (54508689) (1562500) := by simp only [q11EdgeEndpoint0082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54508689 : Int) * 1 * (50000000 : Int) = (54508689 : Int) * 1562500 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK) = N3.frac (54508689) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : ((1198658747407 : Int)-1) * 50000000 < (54508689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54508689 : Int) * 1099511627776 ≤ (1198658747407 : Int) * 50000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK)) = N3.frac (1198658747407) 1099511627776 := root129_rup_cert (1198658747407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F03LogUp = N3.frac (1198658747407) (1099511627776) := by simp only [q11EdgeEndpoint0082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1198658747407 : Int) * 1099511627776 = (1198658747407 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082F03LogArgument / pow2z q11EdgeEndpoint0082F03LogK)) = q11EdgeEndpoint0082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F03LogY_exact : logCoordinate q11EdgeEndpoint0082F03LogDown = q11EdgeEndpoint0082F03LogY := by
  have hBridge1 : q11EdgeEndpoint0082F03LogDown = N3.frac (599329373703) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((599329373703 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49573559815 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082F03LogDown - (1 : Rat)) = N3.frac (49573559815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((599329373703 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149085187591 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082F03LogDown + (1 : Rat)) = N3.frac (1149085187591) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49573559815 : Int) * 549755813888 * (1149085187591 : Int) = (49573559815 : Int) * 549755813888 * (1149085187591 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082F03LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F03LogDown + (1 : Rat))) = N3.frac (49573559815) (1149085187591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082F03LogDown = ((q11EdgeEndpoint0082F03LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082F03LogDown = N3.frac (49573559815) (1149085187591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49573559815 : Int) * 1149085187591 = (49573559815 : Int) * 1149085187591 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082F03LogDown = q11EdgeEndpoint0082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082F03LogH0 : Rat := ((2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868 : Rat) / 2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893)
def q11EdgeEndpoint0082F03LogH1 : Rat := ((702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711 : Rat) / 2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053)
def q11EdgeEndpoint0082F03LogH2 : Rat := ((1597439475555463108146029337445954002935457064829138570849946010968104488288 : Rat) / 7976577646900952687442570127169892818338699532835004395090507878251381447065)
def q11EdgeEndpoint0082F03LogH3 : Rat := ((172851554672666162864739281076434469650133996861839 : Rat) / 1208209204710911900539529158212555198198970257197973)
def q11EdgeEndpoint0082F03LogH4 : Rat := ((14546482292246062709724116 : Rat) / 130719280065763322377944819)
def q11EdgeEndpoint0082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F03LogP1 : Rat := ((2457537832731382834225 : Rat) / 1320396768341043660383281)
def q11EdgeEndpoint0082F03LogP2 : Rat := ((6039492199306062194101564650598993831350625 : Rat) / 1743447625845471717950258525559242710243824324961)
def q11EdgeEndpoint0082F03LogP3 : Rat := ((14842280570280712910957768724987013233340952546651511772225140625 : Rat) / 2302042610938225883821809560510791578164126849303031571454692028355377041)
def q11EdgeEndpoint0082F03LogP4 : Rat := ((36475466025478776068464121108631831678983100953231322239567864120808600985111687890625 : Rat) / 3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521)
def q11EdgeEndpoint0082F03LogP5 : Rat := ((89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625 : Rat) / 4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401)
def q11EdgeEndpoint0082F03LogP6 : Rat := ((220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625 : Rat) / 5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681)
theorem q11EdgeEndpoint0082F03LogH6_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 6 0 = q11EdgeEndpoint0082F03LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082F03LogH5_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 5 1 = q11EdgeEndpoint0082F03LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2457537832731382834225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320396768341043660383281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH6)) = q11EdgeEndpoint0082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 5 0 q11EdgeEndpoint0082F03LogH6 q11EdgeEndpoint0082F03LogH5 q11EdgeEndpoint0082F03LogH6_exact hBridge32
theorem q11EdgeEndpoint0082F03LogH4_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 4 2 = q11EdgeEndpoint0082F03LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH4 = N3.frac (14546482292246062709724116) (130719280065763322377944819) := by simp only [q11EdgeEndpoint0082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14524364451751480264216091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2457537832731382834225 : Int) * (1 : Int) * (14524364451751480264216091 : Int) = (2457537832731382834225 : Int) * 1320396768341043660383281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH5) = N3.frac (2457537832731382834225) (14524364451751480264216091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14524364451751480264216091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130719280065763322377944819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14524364451751480264216091 + (2457537832731382834225 : Int) * 9) * (130719280065763322377944819 : Int) = (14546482292246062709724116 : Int) * 9 * 14524364451751480264216091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH5)) = N3.frac (14546482292246062709724116) (130719280065763322377944819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130719280065763322377944819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130719280065763322377944819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14546482292246062709724116 : Int) * 130719280065763322377944819 = (14546482292246062709724116 : Int) * 130719280065763322377944819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH5)) = q11EdgeEndpoint0082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 4 1 q11EdgeEndpoint0082F03LogH5 q11EdgeEndpoint0082F03LogH4 q11EdgeEndpoint0082F03LogH5_exact hBridge32
theorem q11EdgeEndpoint0082F03LogH3_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 3 3 = q11EdgeEndpoint0082F03LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH3 = N3.frac (172851554672666162864739281076434469650133996861839) (1208209204710911900539529158212555198198970257197973) := by simp only [q11EdgeEndpoint0082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F03LogH4 = N3.frac (14546482292246062709724116) (130719280065763322377944819) := by simp only [q11EdgeEndpoint0082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130719280065763322377944819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172601314958701700077075594030365028314138608171139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2457537832731382834225 : Int) * (14546482292246062709724116 : Int) * (172601314958701700077075594030365028314138608171139 : Int) = (35748530566351826809098149438491619427912670100 : Int) * 1320396768341043660383281 * 130719280065763322377944819 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH4) = N3.frac (35748530566351826809098149438491619427912670100) (172601314958701700077075594030365028314138608171139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172601314958701700077075594030365028314138608171139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1208209204710911900539529158212555198198970257197973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172601314958701700077075594030365028314138608171139 + (35748530566351826809098149438491619427912670100 : Int) * 7) * (1208209204710911900539529158212555198198970257197973 : Int) = (172851554672666162864739281076434469650133996861839 : Int) * 7 * 172601314958701700077075594030365028314138608171139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH4)) = N3.frac (172851554672666162864739281076434469650133996861839) (1208209204710911900539529158212555198198970257197973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1208209204710911900539529158212555198198970257197973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1208209204710911900539529158212555198198970257197973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (172851554672666162864739281076434469650133996861839 : Int) * 1208209204710911900539529158212555198198970257197973 = (172851554672666162864739281076434469650133996861839 : Int) * 1208209204710911900539529158212555198198970257197973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH4)) = q11EdgeEndpoint0082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 3 2 q11EdgeEndpoint0082F03LogH4 q11EdgeEndpoint0082F03LogH3 q11EdgeEndpoint0082F03LogH4_exact hBridge32
theorem q11EdgeEndpoint0082F03LogH2_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 2 4 = q11EdgeEndpoint0082F03LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH2 = N3.frac (1597439475555463108146029337445954002935457064829138570849946010968104488288) (7976577646900952687442570127169892818338699532835004395090507878251381447065) := by simp only [q11EdgeEndpoint0082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F03LogH3 = N3.frac (172851554672666162864739281076434469650133996861839) (1208209204710911900539529158212555198198970257197973) := by simp only [q11EdgeEndpoint0082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1208209204710911900539529158212555198198970257197973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1595315529380190537488514025433978563667739906567000879018101575650276289413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2457537832731382834225 : Int) * (172851554672666162864739281076434469650133996861839 : Int) * (1595315529380190537488514025433978563667739906567000879018101575650276289413 : Int) = (424789235054514131503062402395087853543431652427538366368887063565639775 : Int) * 1320396768341043660383281 * 1208209204710911900539529158212555198198970257197973 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH3) = N3.frac (424789235054514131503062402395087853543431652427538366368887063565639775) (1595315529380190537488514025433978563667739906567000879018101575650276289413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1595315529380190537488514025433978563667739906567000879018101575650276289413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7976577646900952687442570127169892818338699532835004395090507878251381447065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1595315529380190537488514025433978563667739906567000879018101575650276289413 + (424789235054514131503062402395087853543431652427538366368887063565639775 : Int) * 5) * (7976577646900952687442570127169892818338699532835004395090507878251381447065 : Int) = (1597439475555463108146029337445954002935457064829138570849946010968104488288 : Int) * 5 * 1595315529380190537488514025433978563667739906567000879018101575650276289413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH3)) = N3.frac (1597439475555463108146029337445954002935457064829138570849946010968104488288) (7976577646900952687442570127169892818338699532835004395090507878251381447065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7976577646900952687442570127169892818338699532835004395090507878251381447065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7976577646900952687442570127169892818338699532835004395090507878251381447065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1597439475555463108146029337445954002935457064829138570849946010968104488288 : Int) * 7976577646900952687442570127169892818338699532835004395090507878251381447065 = (1597439475555463108146029337445954002935457064829138570849946010968104488288 : Int) * 7976577646900952687442570127169892818338699532835004395090507878251381447065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH3)) = q11EdgeEndpoint0082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 2 3 q11EdgeEndpoint0082F03LogH3 q11EdgeEndpoint0082F03LogH2 q11EdgeEndpoint0082F03LogH3_exact hBridge32
theorem q11EdgeEndpoint0082F03LogH1_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 1 5 = q11EdgeEndpoint0082F03LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH1 = N3.frac (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711) (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053) := by simp only [q11EdgeEndpoint0082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F03LogH2 = N3.frac (1597439475555463108146029337445954002935457064829138570849946010968104488288) (7976577646900952687442570127169892818338699532835004395090507878251381447065) := by simp only [q11EdgeEndpoint0082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7976577646900952687442570127169892818338699532835004395090507878251381447065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2457537832731382834225 : Int) * (1597439475555463108146029337445954002935457064829138570849946010968104488288 : Int) * (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) = (785153589335225922736765338314719367909389110491040642330937930085020641197369221667204151611360 : Int) * 1320396768341043660383281 * 7976577646900952687442570127169892818338699532835004395090507878251381447065 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH2) = N3.frac (785153589335225922736765338314719367909389110491040642330937930085020641197369221667204151611360) (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 + (785153589335225922736765338314719367909389110491040642330937930085020641197369221667204151611360 : Int) * 3) * (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) = (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711 : Int) * 3 * 2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH2)) = N3.frac (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711) (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711 : Int) * 2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 = (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711 : Int) * 2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH2)) = q11EdgeEndpoint0082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 1 4 q11EdgeEndpoint0082F03LogH2 q11EdgeEndpoint0082F03LogH1 q11EdgeEndpoint0082F03LogH2_exact hBridge32
theorem q11EdgeEndpoint0082F03LogH0_exact : hsum (q11EdgeEndpoint0082F03LogY ^ 2) 0 6 = q11EdgeEndpoint0082F03LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge8 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F03LogH0 = N3.frac (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868) (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893) := by simp only [q11EdgeEndpoint0082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F03LogH1 = N3.frac (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711) (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053) := by simp only [q11EdgeEndpoint0082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2457537832731382834225 : Int) * (702934976748630184766112965379819363848788815908104279186818727302348201431341340206147976839112711 : Int) * (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) = (1727489299309913608810170303927237455340583232422913370015048292930118166490376710122876963215761717664922463405403333975 : Int) * 1320396768341043660383281 * 2106449469477884876530128600124513933442638280392839715633463368116789542370431912953442318062504053 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH1) = N3.frac (1727489299309913608810170303927237455340583232422913370015048292930118166490376710122876963215761717664922463405403333975) (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 + (1727489299309913608810170303927237455340583232422913370015048292930118166490376710122876963215761717664922463405403333975 : Int) * 1) * (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) = (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868 : Int) * 1 * 2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH1)) = N3.frac (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868) (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868 : Int) * 2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 = (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868 : Int) * 2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F03LogY ^ 2) * q11EdgeEndpoint0082F03LogH1)) = q11EdgeEndpoint0082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 0 5 q11EdgeEndpoint0082F03LogH1 q11EdgeEndpoint0082F03LogH0 q11EdgeEndpoint0082F03LogH1_exact hBridge32
theorem q11EdgeEndpoint0082F03LogP0_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F03LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F03LogP1_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F03LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP1 = N3.frac (2457537832731382834225) (1320396768341043660383281) := by simp only [q11EdgeEndpoint0082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge10 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2457537832731382834225 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1 * 1320396768341043660383281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogP0 * (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2457537832731382834225 : Int) * 1320396768341043660383281 = (2457537832731382834225 : Int) * 1320396768341043660383281 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03LogP0 * (q11EdgeEndpoint0082F03LogY ^ 2)) = q11EdgeEndpoint0082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 0 q11EdgeEndpoint0082F03LogP0 q11EdgeEndpoint0082F03LogP1 q11EdgeEndpoint0082F03LogP0_exact hBridge19
theorem q11EdgeEndpoint0082F03LogP2_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F03LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP2 = N3.frac (6039492199306062194101564650598993831350625) (1743447625845471717950258525559242710243824324961) := by simp only [q11EdgeEndpoint0082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03LogP1 = N3.frac (2457537832731382834225) (1320396768341043660383281) := by simp only [q11EdgeEndpoint0082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge10 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge9.trans hBridge8
  have hInt11 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1743447625845471717950258525559242710243824324961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2457537832731382834225 : Int) * (2457537832731382834225 : Int) * (1743447625845471717950258525559242710243824324961 : Int) = (6039492199306062194101564650598993831350625 : Int) * 1320396768341043660383281 * 1320396768341043660383281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogP1 * (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (6039492199306062194101564650598993831350625) (1743447625845471717950258525559242710243824324961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743447625845471717950258525559242710243824324961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1743447625845471717950258525559242710243824324961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6039492199306062194101564650598993831350625 : Int) * 1743447625845471717950258525559242710243824324961 = (6039492199306062194101564650598993831350625 : Int) * 1743447625845471717950258525559242710243824324961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03LogP1 * (q11EdgeEndpoint0082F03LogY ^ 2)) = q11EdgeEndpoint0082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 1 q11EdgeEndpoint0082F03LogP1 q11EdgeEndpoint0082F03LogP2 q11EdgeEndpoint0082F03LogP1_exact hBridge19
theorem q11EdgeEndpoint0082F03LogP3_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F03LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP3 = N3.frac (14842280570280712910957768724987013233340952546651511772225140625) (2302042610938225883821809560510791578164126849303031571454692028355377041) := by simp only [q11EdgeEndpoint0082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03LogP2 = N3.frac (6039492199306062194101564650598993831350625) (1743447625845471717950258525559242710243824324961) := by simp only [q11EdgeEndpoint0082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge10 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge9.trans hBridge8
  have hInt11 : (1743447625845471717950258525559242710243824324961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2302042610938225883821809560510791578164126849303031571454692028355377041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6039492199306062194101564650598993831350625 : Int) * (2457537832731382834225 : Int) * (2302042610938225883821809560510791578164126849303031571454692028355377041 : Int) = (14842280570280712910957768724987013233340952546651511772225140625 : Int) * 1743447625845471717950258525559242710243824324961 * 1320396768341043660383281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogP2 * (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (14842280570280712910957768724987013233340952546651511772225140625) (2302042610938225883821809560510791578164126849303031571454692028355377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2302042610938225883821809560510791578164126849303031571454692028355377041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2302042610938225883821809560510791578164126849303031571454692028355377041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14842280570280712910957768724987013233340952546651511772225140625 : Int) * 2302042610938225883821809560510791578164126849303031571454692028355377041 = (14842280570280712910957768724987013233340952546651511772225140625 : Int) * 2302042610938225883821809560510791578164126849303031571454692028355377041 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03LogP2 * (q11EdgeEndpoint0082F03LogY ^ 2)) = q11EdgeEndpoint0082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 2 q11EdgeEndpoint0082F03LogP2 q11EdgeEndpoint0082F03LogP3 q11EdgeEndpoint0082F03LogP2_exact hBridge19
theorem q11EdgeEndpoint0082F03LogP4_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F03LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP4 = N3.frac (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625) (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521) := by simp only [q11EdgeEndpoint0082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03LogP3 = N3.frac (14842280570280712910957768724987013233340952546651511772225140625) (2302042610938225883821809560510791578164126849303031571454692028355377041) := by simp only [q11EdgeEndpoint0082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge10 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge9.trans hBridge8
  have hInt11 : (2302042610938225883821809560510791578164126849303031571454692028355377041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14842280570280712910957768724987013233340952546651511772225140625 : Int) * (2457537832731382834225 : Int) * (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 : Int) = (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625 : Int) * 2302042610938225883821809560510791578164126849303031571454692028355377041 * 1320396768341043660383281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogP3 * (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625) (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625 : Int) * 3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 = (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625 : Int) * 3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03LogP3 * (q11EdgeEndpoint0082F03LogY ^ 2)) = q11EdgeEndpoint0082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 3 q11EdgeEndpoint0082F03LogP3 q11EdgeEndpoint0082F03LogP4 q11EdgeEndpoint0082F03LogP3_exact hBridge19
theorem q11EdgeEndpoint0082F03LogP5_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F03LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP5 = N3.frac (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625) (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401) := by simp only [q11EdgeEndpoint0082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03LogP4 = N3.frac (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625) (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521) := by simp only [q11EdgeEndpoint0082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge10 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge9.trans hBridge8
  have hInt11 : (3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36475466025478776068464121108631831678983100953231322239567864120808600985111687890625 : Int) * (2457537832731382834225 : Int) * (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 : Int) = (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625 : Int) * 3039609624066211943044918614898288504246231284838152547811635451827979137619670870062687327651521 * 1320396768341043660383281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogP4 * (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625) (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625 : Int) * 4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 = (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625 : Int) * 4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03LogP4 * (q11EdgeEndpoint0082F03LogY ^ 2)) = q11EdgeEndpoint0082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 4 q11EdgeEndpoint0082F03LogP4 q11EdgeEndpoint0082F03LogP5 q11EdgeEndpoint0082F03LogP4_exact hBridge19
theorem q11EdgeEndpoint0082F03LogP6_exact : (q11EdgeEndpoint0082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F03LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082F03LogP6 = N3.frac (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625) (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681) := by simp only [q11EdgeEndpoint0082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03LogP5 = N3.frac (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625) (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401) := by simp only [q11EdgeEndpoint0082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge10 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge9.trans hBridge8
  have hInt11 : (4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89639837724122297822699163062629899649711848046669037792174617039941974251811124123835328942618924306640625 : Int) * (2457537832731382834225 : Int) * (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 : Int) = (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625 : Int) * 4013490724635360859927300237648209158307520355541675202005154749015940437039399773164056218193193745090518788036462620401 * 1320396768341043660383281 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03LogP5 * (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625) (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625 : Int) * 5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 = (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625 : Int) * 5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03LogP5 * (q11EdgeEndpoint0082F03LogY ^ 2)) = q11EdgeEndpoint0082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03LogY ^ 2) 5 q11EdgeEndpoint0082F03LogP5 q11EdgeEndpoint0082F03LogP6 q11EdgeEndpoint0082F03LogP5_exact hBridge19
def q11EdgeEndpoint0082F03LogPositive : QI := ⟨((1952772792739 : Rat) / 549755813888), ((488193198185 : Rat) / 137438953472)⟩
theorem q11EdgeEndpoint0082F03LogPositive_exact : logPos q11EdgeEndpoint0082F03LogArgument q11EdgeEndpoint0082F03LogK = q11EdgeEndpoint0082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082F03LogArgument q11EdgeEndpoint0082F03LogK q11EdgeEndpoint0082F03LogDown q11EdgeEndpoint0082F03LogUp q11EdgeEndpoint0082F03LogY q11EdgeEndpoint0082F03LogH0 q11EdgeEndpoint0082F03LogP6 q11EdgeEndpoint0082F03LogPositive
    q11EdgeEndpoint0082F03LogDown_exact q11EdgeEndpoint0082F03LogUp_exact q11EdgeEndpoint0082F03LogY_exact q11EdgeEndpoint0082F03LogH0_exact q11EdgeEndpoint0082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03LogDown = N3.frac (599329373703) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F03LogUp = N3.frac (1198658747407) (1099511627776) := by simp only [q11EdgeEndpoint0082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F03LogY = N3.frac (49573559815) (1149085187591) := by simp only [q11EdgeEndpoint0082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F03LogH0 = N3.frac (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868) (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893) := by simp only [q11EdgeEndpoint0082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082F03LogP6 = N3.frac (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625) (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681) := by simp only [q11EdgeEndpoint0082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (599329373703 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1149085187591 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1149085187591 ≤ (49573559815 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpoint0082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49573559815 : Int) * (2783076561471614989538429234994136184162452189622803828359587289360976841034794419512813836171099027065394442572673999271868 : Int) * (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) = (137967012389837630108533920922126501299833179299343787873194993817850098555868127651946679866387588192514635315445036987399214744784420 : Int) * 1149085187591 * 2781349072172305075929619064690208946707111606390380914989572241068046722868304042802690959207883265347729520109268595937893 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0) = N3.frac (137967012389837630108533920922126501299833179299343787873194993817850098555868127651946679866387588192514635315445036987399214744784420) (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (137967012389837630108533920922126501299833179299343787873194993817850098555868127651946679866387588192514635315445036987399214744784420 : Int) * (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) = (275934024779675260217067841844253002599666358598687575746389987635700197111736255303893359732775176385029270630890073974798429489568840 : Int) * 1 * 3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) = N3.frac (275934024779675260217067841844253002599666358598687575746389987635700197111736255303893359732775176385029270630890073974798429489568840) (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6089462252914299894043229501752495255252548733419778261497772394713433036395090480926941412433322155111044136755957348020860175177614455816433051902637514471 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49573559815 : Int) * (220293292526932364468192061413235224223812101661358048086242205856763564745372473210604767615724516401951506019136563301025390625 : Int) * (6089462252914299894043229501752495255252548733419778261497772394713433036395090480926941412433322155111044136755957348020860175177614455816433051902637514471 : Int) = (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * 1149085187591 * 5299400182575284025605698320275646846337460833732198228017052352755945061117846391493248093764533518171794888446705360713049821080151137269915681 := by decide +kernel
  have hBridge31 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) = N3.frac (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375) (6089462252914299894043229501752495255252548733419778261497772394713433036395090480926941412433322155111044136755957348020860175177614455816433051902637514471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1149085187591 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (49573559815 : Int) * (49573559815 : Int) * (1320396768341043660383281 : Int) = (2457537832731382834225 : Int) * 1149085187591 * 1149085187591 := by decide +kernel
  have hBridge36 : (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) = N3.frac (2457537832731382834225) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpoint0082F03LogY ^ 2) = (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogY) := pow_two q11EdgeEndpoint0082F03LogY
  have hBridge38 : (q11EdgeEndpoint0082F03LogY ^ 2) = N3.frac (2457537832731382834225) (1320396768341043660383281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1320396768341043660383281 - (2457537832731382834225 : Int) * 1) * (1320396768341043660383281 : Int) = (1317939230508312277549056 : Int) * 1 * 1320396768341043660383281 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2)) = N3.frac (1317939230508312277549056) (1320396768341043660383281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6089462252914299894043229501752495255252548733419778261497772394713433036395090480926941412433322155111044136755957348020860175177614455816433051902637514471 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1320396768341043660383281 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6078128474896705368044090249806462798041146057145007318524289761327662358393121740373666334981173975632956186766173416029650247850283895755221931203542122496 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1317939230508312277549056 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * 1320396768341043660383281 * (6078128474896705368044090249806462798041146057145007318524289761327662358393121740373666334981173975632956186766173416029650247850283895755221931203542122496 : Int) = (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * 6089462252914299894043229501752495255252548733419778261497772394713433036395090480926941412433322155111044136755957348020860175177614455816433051902637514471 * (1317939230508312277549056 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))) = N3.frac (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375) (6078128474896705368044090249806462798041146057145007318524289761327662358393121740373666334981173975632956186766173416029650247850283895755221931203542122496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6078128474896705368044090249806462798041146057145007318524289761327662358393121740373666334981173975632956186766173416029650247850283895755221931203542122496 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * (3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 : Int) = (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * 1 * 6078128474896705368044090249806462798041146057145007318524289761327662358393121740373666334981173975632956186766173416029650247850283895755221931203542122496 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2)))) = N3.frac (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375) (3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeEndpoint0082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeEndpoint0082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeEndpoint0082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpoint0082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1198658747407 : Int) * 549755813888 - (599329373703 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeEndpoint0082F03LogUp - q11EdgeEndpoint0082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1198658747406 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (599329373703 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1198658747406 : Int) = (1 : Int) * 1099511627776 * (599329373703 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpoint0082F03LogUp - q11EdgeEndpoint0082F03LogDown) / q11EdgeEndpoint0082F03LogDown) = N3.frac (1) (1198658747406) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((275934024779675260217067841844253002599666358598687575746389987635700197111736255303893359732775176385029270630890073974798429489568840 : Int) * 3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 - (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * 3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763) * (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) = (60610712714864461592240788264307995326961541761143718973523381389078955118421679989421970832573307696461007727737752419725593638933551420746860312862508195215 : Int) * 3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 * 3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) = N3.frac (60610712714864461592240788264307995326961541761143718973523381389078955118421679989421970832573307696461007727737752419725593638933551420746860312862508195215) (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpoint0082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((60610712714864461592240788264307995326961541761143718973523381389078955118421679989421970832573307696461007727737752419725593638933551420746860312862508195215 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288) * (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 : Int) = (237812036098534830814665514524737922047281953237363330788886230605136446032909504213103843932914909014945415208865225906762659568351822838626248774370156731844419566100361823 : Int) * 702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogK : Rat) * L2.lo)) = N3.frac (237812036098534830814665514524737922047281953237363330788886230605136446032909504213103843932914909014945415208865225906762659568351822838626248774370156731844419566100361823) (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((275934024779675260217067841844253002599666358598687575746389987635700197111736255303893359732775176385029270630890073974798429489568840 : Int) * 3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 + (10920722713927174068423299821377169820724086169030194070934974270617811899217347545160400539722294248414091566368998955456916052982177734375 : Int) * 3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763) * (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) = (60610712714864466637614682098662414938526059237396176148051191481028615890379793014851068270987873560566057079437695187035897301411068841842076790628621476465 : Int) * 3196007020353166976049467821662718711827927861962864208078738842436522742743077940611953834260990270728125405460687311381098958490285763 * 3039064237448352684022045124903231399020573028572503659262144880663831179196560870186833167490586987816478093383086708014825123925141947877610965601771061248 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) = N3.frac (60610712714864466637614682098662414938526059237396176148051191481028615890379793014851068270987873560566057079437695187035897301411068841842076790628621476465) (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1198658747406 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((60610712714864466637614682098662414938526059237396176148051191481028615890379793014851068270987873560566057079437695187035897301411068841842076790628621476465 : Int) * 1198658747406 + (1 : Int) * 702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288) * (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) = (60610712715450141117836687796034561266941877358345432619371840191009933109417222865988849223960988096878068067868691868586420685563132356263642183088542835313 : Int) * 702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 * 1198658747406 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogUp - q11EdgeEndpoint0082F03LogDown) / q11EdgeEndpoint0082F03LogDown)) = N3.frac (60610712715450141117836687796034561266941877358345432619371840191009933109417222865988849223960988096878068067868691868586420685563132356263642183088542835313) (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpoint0082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((60610712715450141117836687796034561266941877358345432619371840191009933109417222865988849223960988096878068067868691868586420685563132356263642183088542835313 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288) * (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 : Int) = (237812036098590685567120846205606014897969533128231035744151010711674476630352447806485115619789270835689248049649543630970428890221391289866207050008696388473661572904832417 : Int) * 702023838850569470009092423852646453173752369600248345289555467433345002394405561013158461690325594185606439571493029551424603626707789959728133054009115148288 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogUp - q11EdgeEndpoint0082F03LogDown) / q11EdgeEndpoint0082F03LogDown)) + ((q11EdgeEndpoint0082F03LogK : Rat) * L2.hi)) = N3.frac (237812036098590685567120846205606014897969533128231035744151010711674476630352447806485115619789270835689248049649543630970428890221391289866207050008696388473661572904832417) (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3905545585478 : Int) * 66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 ≤ (237812036098534830814665514524737922047281953237363330788886230605136446032909504213103843932914909014945415208865225906762659568351822838626248774370156731844419566100361823 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (237812036098534830814665514524737922047281953237363330788886230605136446032909504213103843932914909014945415208865225906762659568351822838626248774370156731844419566100361823 : Int) * 1099511627776 < ((3905545585478 : Int)+1) * 66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogK : Rat) * L2.lo))) = N3.frac (3905545585478) 1099511627776 := root129_rdn_cert (3905545585478 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3905545585480 : Int)-1) * 66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 < (237812036098590685567120846205606014897969533128231035744151010711674476630352447806485115619789270835689248049649543630970428890221391289866207050008696388473661572904832417 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (237812036098590685567120846205606014897969533128231035744151010711674476630352447806485115619789270835689248049649543630970428890221391289866207050008696388473661572904832417 : Int) * 1099511627776 ≤ (3905545585480 : Int) * 66950210461670825005444757828964848821044194183373293427424952262243747939529949284854742211372908991394657094144156413214168894453791614506543450737868800000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogUp - q11EdgeEndpoint0082F03LogDown) / q11EdgeEndpoint0082F03LogDown)) + ((q11EdgeEndpoint0082F03LogK : Rat) * L2.hi))) = N3.frac (3905545585480) 1099511627776 := root129_rup_cert (3905545585480 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpoint0082F03LogPositive.lo = N3.frac (1952772792739) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpoint0082F03LogPositive.hi = N3.frac (488193198185) (137438953472) := by simp only [q11EdgeEndpoint0082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3905545585478 : Int) * 549755813888 = (1952772792739 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3905545585480 : Int) * 137438953472 = (488193198185 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F03LogY * q11EdgeEndpoint0082F03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F03LogY ^ 2))))) + ((q11EdgeEndpoint0082F03LogUp - q11EdgeEndpoint0082F03LogDown) / q11EdgeEndpoint0082F03LogDown)) + ((q11EdgeEndpoint0082F03LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpoint0082F03LogValue : QI := ⟨((1952772792739 : Rat) / 549755813888), ((488193198185 : Rat) / 137438953472)⟩
theorem q11EdgeEndpoint0082F03LogValue_exact : logI q11EdgeEndpoint0082F03LogArgument = q11EdgeEndpoint0082F03LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082F03LogArgument q11EdgeEndpoint0082F03LogK q11EdgeEndpoint0082F03LogPositive q11EdgeEndpoint0082F03LogValue q11EdgeEndpoint0082F03LogK_exact q11EdgeEndpoint0082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03LogArgument = N3.frac (54508689) (1562500) := by simp only [q11EdgeEndpoint0082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (54508689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F03LogPositive.lo = N3.frac (1952772792739) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F03LogPositive.hi = N3.frac (488193198185) (137438953472) := by simp only [q11EdgeEndpoint0082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F03LogValue.lo = N3.frac (1952772792739) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F03LogValue.hi = N3.frac (488193198185) (137438953472) := by simp only [q11EdgeEndpoint0082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1952772792739 : Int) * 549755813888 = (1952772792739 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F03LogPositive.lo = q11EdgeEndpoint0082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (488193198185 : Int) * 137438953472 = (488193198185 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F03LogPositive.hi = q11EdgeEndpoint0082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082F03AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082F03AtanArgument = q11EdgeEndpoint0082F03AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F03AtanArgument = q11EdgeEndpoint0082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F03AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082F03AtanMagnitude = q11EdgeEndpoint0082F03AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082F03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F03AtanMagnitude = q11EdgeEndpoint0082F03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F03AtanIndex_exact : atIdx q11EdgeEndpoint0082F03AtanReduced = q11EdgeEndpoint0082F03AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082F03AtanIndex]
theorem q11EdgeEndpoint0082F03AtanRatio_exact : (q11EdgeEndpoint0082F03AtanReduced - (q11EdgeEndpoint0082F03AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082F03AtanReduced * ((q11EdgeEndpoint0082F03AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082F03AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F03AtanReduced - ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F03AtanReduced * ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082F03AtanReduced * ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F03AtanReduced - ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F03AtanReduced * ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082F03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F03AtanReduced - ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F03AtanReduced * ((q11EdgeEndpoint0082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082F03AtanDown_exact : rdn q11EdgeEndpoint0082F03AtanRatio = q11EdgeEndpoint0082F03AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082F03AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082F03AtanRatio) = q11EdgeEndpoint0082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082F03AtanUp_exact : rup q11EdgeEndpoint0082F03AtanRatio = q11EdgeEndpoint0082F03AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082F03AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082F03AtanRatio) = q11EdgeEndpoint0082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082F03AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082F03AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082F03AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082F03AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F03AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F03AtanH6_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082F03AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082F03AtanH5_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082F03AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH6)) = q11EdgeEndpoint0082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F03AtanDown ^ 2) 5 0 q11EdgeEndpoint0082F03AtanH6 q11EdgeEndpoint0082F03AtanH5 q11EdgeEndpoint0082F03AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082F03AtanH4_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082F03AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH5)) = q11EdgeEndpoint0082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F03AtanDown ^ 2) 4 1 q11EdgeEndpoint0082F03AtanH5 q11EdgeEndpoint0082F03AtanH4 q11EdgeEndpoint0082F03AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082F03AtanH3_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082F03AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH4)) = q11EdgeEndpoint0082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F03AtanDown ^ 2) 3 2 q11EdgeEndpoint0082F03AtanH4 q11EdgeEndpoint0082F03AtanH3 q11EdgeEndpoint0082F03AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082F03AtanH2_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082F03AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH3)) = q11EdgeEndpoint0082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F03AtanDown ^ 2) 2 3 q11EdgeEndpoint0082F03AtanH3 q11EdgeEndpoint0082F03AtanH2 q11EdgeEndpoint0082F03AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082F03AtanH1_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082F03AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH2)) = q11EdgeEndpoint0082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F03AtanDown ^ 2) 1 4 q11EdgeEndpoint0082F03AtanH2 q11EdgeEndpoint0082F03AtanH1 q11EdgeEndpoint0082F03AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082F03AtanH0_exact : hsum (-q11EdgeEndpoint0082F03AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082F03AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F03AtanDown ^ 2)) * q11EdgeEndpoint0082F03AtanH1)) = q11EdgeEndpoint0082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F03AtanDown ^ 2) 0 5 q11EdgeEndpoint0082F03AtanH1 q11EdgeEndpoint0082F03AtanH0 q11EdgeEndpoint0082F03AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082F03AtanP0_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F03AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F03AtanP1_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F03AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03AtanP0 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03AtanP0 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = q11EdgeEndpoint0082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03AtanDown ^ 2) 0 q11EdgeEndpoint0082F03AtanP0 q11EdgeEndpoint0082F03AtanP1 q11EdgeEndpoint0082F03AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082F03AtanP2_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F03AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03AtanP1 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03AtanP1 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = q11EdgeEndpoint0082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03AtanDown ^ 2) 1 q11EdgeEndpoint0082F03AtanP1 q11EdgeEndpoint0082F03AtanP2 q11EdgeEndpoint0082F03AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082F03AtanP3_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F03AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03AtanP2 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03AtanP2 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = q11EdgeEndpoint0082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03AtanDown ^ 2) 2 q11EdgeEndpoint0082F03AtanP2 q11EdgeEndpoint0082F03AtanP3 q11EdgeEndpoint0082F03AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082F03AtanP4_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F03AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03AtanP3 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03AtanP3 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = q11EdgeEndpoint0082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03AtanDown ^ 2) 3 q11EdgeEndpoint0082F03AtanP3 q11EdgeEndpoint0082F03AtanP4 q11EdgeEndpoint0082F03AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082F03AtanP5_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F03AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03AtanP4 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03AtanP4 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = q11EdgeEndpoint0082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03AtanDown ^ 2) 4 q11EdgeEndpoint0082F03AtanP4 q11EdgeEndpoint0082F03AtanP5 q11EdgeEndpoint0082F03AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082F03AtanP6_exact : (q11EdgeEndpoint0082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F03AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082F03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanDown) := pow_two q11EdgeEndpoint0082F03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F03AtanP5 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F03AtanP5 * (q11EdgeEndpoint0082F03AtanDown ^ 2)) = q11EdgeEndpoint0082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F03AtanDown ^ 2) 5 q11EdgeEndpoint0082F03AtanP5 q11EdgeEndpoint0082F03AtanP6 q11EdgeEndpoint0082F03AtanP5_exact hBridge19
def q11EdgeEndpoint0082F03AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F03AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F03AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F03AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082F03AtanSeries_exact : atser q11EdgeEndpoint0082F03AtanRatio = q11EdgeEndpoint0082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082F03AtanRatio q11EdgeEndpoint0082F03AtanDown q11EdgeEndpoint0082F03AtanUp q11EdgeEndpoint0082F03AtanH0 q11EdgeEndpoint0082F03AtanP6 q11EdgeEndpoint0082F03AtanSeries
    q11EdgeEndpoint0082F03AtanDown_exact q11EdgeEndpoint0082F03AtanUp_exact q11EdgeEndpoint0082F03AtanH0_exact q11EdgeEndpoint0082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanH0) - ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanH0) + ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082F03AtanUp - q11EdgeEndpoint0082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanH0) + ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F03AtanUp - q11EdgeEndpoint0082F03AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082F03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082F03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanH0) - ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanH0) + ((q11EdgeEndpoint0082F03AtanDown * q11EdgeEndpoint0082F03AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F03AtanUp - q11EdgeEndpoint0082F03AtanDown)) = q11EdgeEndpoint0082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082F03AtanShifted_exact : atanS q11EdgeEndpoint0082F03AtanReduced = q11EdgeEndpoint0082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082F03AtanReduced q11EdgeEndpoint0082F03AtanRatio q11EdgeEndpoint0082F03AtanIndex q11EdgeEndpoint0082F03AtanSeries q11EdgeEndpoint0082F03AtanShifted
    q11EdgeEndpoint0082F03AtanIndex_exact q11EdgeEndpoint0082F03AtanRatio_exact q11EdgeEndpoint0082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082F03AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082F03AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082F03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082F03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082F03AtanSeries.lo) = q11EdgeEndpoint0082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082F03AtanSeries.hi) = q11EdgeEndpoint0082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082F03AtanPositive_exact : atanP q11EdgeEndpoint0082F03AtanMagnitude = q11EdgeEndpoint0082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082F03AtanMagnitude q11EdgeEndpoint0082F03AtanReduced q11EdgeEndpoint0082F03AtanShifted q11EdgeEndpoint0082F03AtanPositive
    q11EdgeEndpoint0082F03AtanReduced_exact q11EdgeEndpoint0082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082F03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F03AtanShifted.lo = q11EdgeEndpoint0082F03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F03AtanShifted.hi = q11EdgeEndpoint0082F03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082F03AtanValue_exact : atanI q11EdgeEndpoint0082F03AtanArgument = q11EdgeEndpoint0082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082F03AtanArgument q11EdgeEndpoint0082F03AtanMagnitude q11EdgeEndpoint0082F03AtanPositive q11EdgeEndpoint0082F03AtanValue
    q11EdgeEndpoint0082F03AtanMagnitude_exact q11EdgeEndpoint0082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082F03AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082F03AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082F03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082F03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082F03AtanPositive.lo) = q11EdgeEndpoint0082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082F03AtanPositive.hi) = q11EdgeEndpoint0082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082F03 : EV := ⟨⟨((5039701744737 : Rat) / 1099511627776), ((629962718093 : Rat) / 137438953472)⟩, ⟨((1952772792739 : Rat) / 1099511627776), ((488193198185 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082F03AtU_exact : edge q11EdgeEndpoint0082F03U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F03 := by
  refine q11Edge082_exact q11EdgeEndpoint0082F03U q11EdgeEndpoint0082Y q11EdgeEndpoint0082F03LogArgument q11EdgeEndpoint0082F03AtanArgument q11EdgeEndpoint0082F03LogValue q11EdgeEndpoint0082F03AtanValue q11EdgeEndpoint0082F03
    q11EdgeEndpoint0082F03LogArgument_exact q11EdgeEndpoint0082F03AtanArgument_exact q11EdgeEndpoint0082F03LogValue_exact q11EdgeEndpoint0082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F03U = N3.frac (7383) (1250) := by simp only [q11EdgeEndpoint0082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1250 ≤ (7383 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082F03LogValue.lo = N3.frac (1952772792739) (549755813888) := by simp only [q11EdgeEndpoint0082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082F03LogValue.hi = N3.frac (488193198185) (137438953472) := by simp only [q11EdgeEndpoint0082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1952772792739 : Int) * (1099511627776 : Int) = (1952772792739 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) = N3.frac (1952772792739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (488193198185 : Int) * (274877906944 : Int) = (488193198185 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) = N3.frac (488193198185) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082F03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082F03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1952772792739 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853261164963 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) - (1 : Rat)) = N3.frac (853261164963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7383 : Int) * (853261164963 : Int) * (1374389534720000 : Int) = (6299627180921829 : Int) * 1250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) - (1 : Rat))) = N3.frac (6299627180921829) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6299627180921829 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (6299627180921829 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.lo)) = N3.frac (6299627180921829) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((488193198185 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213315291241 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) - (1 : Rat)) = N3.frac (213315291241) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (343597383680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7383 : Int) * (213315291241 : Int) * (343597383680000 : Int) = (1574906795232303 : Int) * 1250 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) - (1 : Rat))) = N3.frac (1574906795232303) (343597383680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343597383680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (343597383680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1574906795232303 : Int) * 1 + (0 : Int) * 343597383680000) * (343597383680000 : Int) = (1574906795232303 : Int) * 343597383680000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.hi)) = N3.frac (1574906795232303) (343597383680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (5039701744737 : Int) * 1374389534720000 ≤ (6299627180921829 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6299627180921829 : Int) * 1099511627776 < ((5039701744737 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.lo))) = N3.frac (5039701744737) 1099511627776 := root129_rdn_cert (5039701744737 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343597383680000 : Nat) := by decide +kernel
  have hInt83 : ((5039701744744 : Int)-1) * 343597383680000 < (1574906795232303 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1574906795232303 : Int) * 1099511627776 ≤ (5039701744744 : Int) * 343597383680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.hi))) = N3.frac (5039701744744) 1099511627776 := root129_rup_cert (5039701744744 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082F03.g.lo = N3.frac (5039701744737) (1099511627776) := by simp only [q11EdgeEndpoint0082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5039701744737 : Int) * 1099511627776 = (5039701744737 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.lo))) = q11EdgeEndpoint0082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082F03.g.hi = N3.frac (629962718093) (137438953472) := by simp only [q11EdgeEndpoint0082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5039701744744 : Int) * 137438953472 = (629962718093 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F03AtanValue.hi))) = q11EdgeEndpoint0082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082F03.l.lo = N3.frac (1952772792739) (1099511627776) := by simp only [q11EdgeEndpoint0082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1952772792739 : Int) * 1099511627776 = (1952772792739 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.lo) = q11EdgeEndpoint0082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082F03.l.hi = N3.frac (488193198185) (274877906944) := by simp only [q11EdgeEndpoint0082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (488193198185 : Int) * 274877906944 = (488193198185 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F03LogValue.hi) = q11EdgeEndpoint0082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082F03.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082F03AtanValue.lo = q11EdgeEndpoint0082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082F03.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082F03AtanValue.hi = q11EdgeEndpoint0082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082F03_exact : edge (q11EdgeEndpoint0082X + frequencyEdge 3) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F03 := by
  rw [q11EdgeEndpoint0082F03U_exact]
  exact q11EdgeEndpoint0082F03AtU_exact

end Li2Lean.P0.Q11Data
end
