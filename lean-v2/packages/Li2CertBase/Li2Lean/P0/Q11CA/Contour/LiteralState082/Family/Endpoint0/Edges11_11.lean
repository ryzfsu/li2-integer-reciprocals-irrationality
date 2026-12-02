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

def q11EdgeEndpoint0082F02U : Rat := ((6133 : Rat) / 1250)
def q11EdgeEndpoint0082F02LogArgument : Rat := ((37613689 : Rat) / 1562500)
def q11EdgeEndpoint0082F02AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F02U_exact : q11EdgeEndpoint0082X + frequencyEdge 2 = q11EdgeEndpoint0082F02U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 2 + (5 : Int) * 625) * (1250 : Int) = (6133 : Int) * 625 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X + frequencyEdge 2) = N3.frac (6133) (1250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082F02U = N3.frac (6133) (1250) := by simp only [q11EdgeEndpoint0082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6133 : Int) * 1250 = (6133 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X + frequencyEdge 2) = q11EdgeEndpoint0082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082F02LogArgument_exact : q11EdgeEndpoint0082F02U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082F02LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082F02U = N3.frac (6133) (1250) := by simp only [q11EdgeEndpoint0082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6133 : Int) * (6133 : Int) * (1562500 : Int) = (37613689 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02U * q11EdgeEndpoint0082F02U) = N3.frac (37613689) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02U ^ 2) = (q11EdgeEndpoint0082F02U * q11EdgeEndpoint0082F02U) := pow_two q11EdgeEndpoint0082F02U
  have hBridge8 : (q11EdgeEndpoint0082F02U ^ 2) = N3.frac (37613689) (1562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((37613689 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (37613689 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082F02U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (37613689) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082F02LogArgument = N3.frac (37613689) (1562500) := by simp only [q11EdgeEndpoint0082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37613689 : Int) * 1562500 = (37613689 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082F02U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082F02AtanArgument_exact : q11EdgeEndpoint0082F02U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F02AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082F02U = N3.frac (6133) (1250) := by simp only [q11EdgeEndpoint0082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082F02U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082F02U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082F02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082F02U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082F02AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082F02LogK : Int := 5
def q11EdgeEndpoint0082F02LogDown : Rat := ((827133768381 : Rat) / 1099511627776)
def q11EdgeEndpoint0082F02LogUp : Rat := ((413566884191 : Rat) / 549755813888)
def q11EdgeEndpoint0082F02LogY : Rat := ((-272377859395 : Rat) / 1926645396157)
theorem q11EdgeEndpoint0082F02LogK_exact : logRed q11EdgeEndpoint0082F02LogArgument = q11EdgeEndpoint0082F02LogK := by
  have hBridge1 : q11EdgeEndpoint0082F02LogArgument = N3.frac (37613689) (1562500) := by simp only [q11EdgeEndpoint0082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-486291 : Int) * 37613689 + (11706367 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082F02LogArgument.num = (37613689 : Int) ∧ q11EdgeEndpoint0082F02LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (-486291) (11706367) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 25 ≤ 37613689 := by decide +kernel
  have hInt6 : (37613689 : Nat) < 2 ^ (25 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 37613689 = 25 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37613689 : Int) * 1 * (50000000 : Int) = (37613689 : Int) * 1562500 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F02LogArgument / pow2z (5 : Int)) = N3.frac (37613689) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (37613689 : Int) * 3 ≤ (4 : Int) * 50000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (50000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 50000000 ≤ (37613689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (25 : Int) - 20 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37613689 : Int) - (Nat.log2 1562500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082F02LogDown_exact : rdn (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK) = q11EdgeEndpoint0082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeEndpoint0082F02LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogArgument = N3.frac (37613689) (1562500) := by simp only [q11EdgeEndpoint0082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37613689 : Int) * 1 * (50000000 : Int) = (37613689 : Int) * 1562500 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK) = N3.frac (37613689) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : (827133768381 : Int) * 50000000 ≤ (37613689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37613689 : Int) * 1099511627776 < ((827133768381 : Int)+1) * 50000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK)) = N3.frac (827133768381) 1099511627776 := root129_rdn_cert (827133768381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F02LogDown = N3.frac (827133768381) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (827133768381 : Int) * 1099511627776 = (827133768381 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK)) = q11EdgeEndpoint0082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F02LogUp_exact : rup (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK) = q11EdgeEndpoint0082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeEndpoint0082F02LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogArgument = N3.frac (37613689) (1562500) := by simp only [q11EdgeEndpoint0082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37613689 : Int) * 1 * (50000000 : Int) = (37613689 : Int) * 1562500 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK) = N3.frac (37613689) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : ((827133768382 : Int)-1) * 50000000 < (37613689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37613689 : Int) * 1099511627776 ≤ (827133768382 : Int) * 50000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK)) = N3.frac (827133768382) 1099511627776 := root129_rup_cert (827133768382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F02LogUp = N3.frac (413566884191) (549755813888) := by simp only [q11EdgeEndpoint0082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (827133768382 : Int) * 549755813888 = (413566884191 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082F02LogArgument / pow2z q11EdgeEndpoint0082F02LogK)) = q11EdgeEndpoint0082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F02LogY_exact : logCoordinate q11EdgeEndpoint0082F02LogDown = q11EdgeEndpoint0082F02LogY := by
  have hBridge1 : q11EdgeEndpoint0082F02LogDown = N3.frac (827133768381) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((827133768381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272377859395 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082F02LogDown - (1 : Rat)) = N3.frac (-272377859395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((827133768381 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926645396157 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082F02LogDown + (1 : Rat)) = N3.frac (1926645396157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-272377859395 : Int) * 1099511627776 * (1926645396157 : Int) = (-272377859395 : Int) * 1099511627776 * (1926645396157 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082F02LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F02LogDown + (1 : Rat))) = N3.frac (-272377859395) (1926645396157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082F02LogDown = ((q11EdgeEndpoint0082F02LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082F02LogDown = N3.frac (-272377859395) (1926645396157) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-272377859395 : Int) * 1926645396157 = (-272377859395 : Int) * 1926645396157 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082F02LogDown = q11EdgeEndpoint0082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082F02LogH0 : Rat := ((491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332 : Rat) / 488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557)
def q11EdgeEndpoint0082F02LogH1 : Rat := ((44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191 : Rat) / 131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893)
def q11EdgeEndpoint0082F02LogH2 : Rat := ((35958102206007070937326527633687550740288708943727384721887104205005110440032 : Rat) / 177220506391383555275664392448203538493010969122767539437382552096102817850785)
def q11EdgeEndpoint0082F02LogH3 : Rat := ((1385639622716526895260402664842174006693427249341599 : Rat) / 9548615171910470827839778794777113651843493725044293)
def q11EdgeEndpoint0082F02LogH4 : Rat := ((41499294592460019681949364 : Rat) / 367484285770763383566496251)
def q11EdgeEndpoint0082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F02LogP1 : Rat := ((74189698288602389766025 : Rat) / 3711962482532963470368649)
def q11EdgeEndpoint0082F02LogP2 : Rat := ((5504111332153852360930710199560611654244300625 : Rat) / 13778665471732281136853937654801029800639962085201)
def q11EdgeEndpoint0082F02LogP3 : Rat := ((408348359079371680191897578761969493165471635924525942451683511265625 : Rat) / 51145889290442584495141238801790342999425965114795826677455281990217263449)
def q11EdgeEndpoint0082F02LogP4 : Rat := ((30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625 : Rat) / 189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401)
def q11EdgeEndpoint0082F02LogP5 : Rat := ((2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625 : Rat) / 704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249)
def q11EdgeEndpoint0082F02LogP6 : Rat := ((166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625 : Rat) / 2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601)
theorem q11EdgeEndpoint0082F02LogH6_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 6 0 = q11EdgeEndpoint0082F02LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082F02LogH5_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 5 1 = q11EdgeEndpoint0082F02LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74189698288602389766025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711962482532963470368649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH6)) = q11EdgeEndpoint0082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 5 0 q11EdgeEndpoint0082F02LogH6 q11EdgeEndpoint0082F02LogH5 q11EdgeEndpoint0082F02LogH6_exact hBridge32
theorem q11EdgeEndpoint0082F02LogH4_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 4 2 = q11EdgeEndpoint0082F02LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH4 = N3.frac (41499294592460019681949364) (367484285770763383566496251) := by simp only [q11EdgeEndpoint0082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40831587307862598174055139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74189698288602389766025 : Int) * (1 : Int) * (40831587307862598174055139 : Int) = (74189698288602389766025 : Int) * 3711962482532963470368649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH5) = N3.frac (74189698288602389766025) (40831587307862598174055139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40831587307862598174055139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (367484285770763383566496251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40831587307862598174055139 + (74189698288602389766025 : Int) * 9) * (367484285770763383566496251 : Int) = (41499294592460019681949364 : Int) * 9 * 40831587307862598174055139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH5)) = N3.frac (41499294592460019681949364) (367484285770763383566496251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367484285770763383566496251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (367484285770763383566496251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41499294592460019681949364 : Int) * 367484285770763383566496251 = (41499294592460019681949364 : Int) * 367484285770763383566496251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH5)) = q11EdgeEndpoint0082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 4 1 q11EdgeEndpoint0082F02LogH5 q11EdgeEndpoint0082F02LogH4 q11EdgeEndpoint0082F02LogH5_exact hBridge32
theorem q11EdgeEndpoint0082F02LogH3_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 3 3 = q11EdgeEndpoint0082F02LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH3 = N3.frac (1385639622716526895260402664842174006693427249341599) (9548615171910470827839778794777113651843493725044293) := by simp only [q11EdgeEndpoint0082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F02LogH4 = N3.frac (41499294592460019681949364) (367484285770763383566496251) := by simp only [q11EdgeEndpoint0082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (367484285770763383566496251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1364087881701495832548539827825301950263356246434899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74189698288602389766025 : Int) * (41499294592460019681949364 : Int) * (1364087881701495832548539827825301950263356246434899 : Int) = (3078820145004437530266119573838865204295857558100 : Int) * 3711962482532963470368649 * 367484285770763383566496251 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH4) = N3.frac (3078820145004437530266119573838865204295857558100) (1364087881701495832548539827825301950263356246434899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1364087881701495832548539827825301950263356246434899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9548615171910470827839778794777113651843493725044293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1364087881701495832548539827825301950263356246434899 + (3078820145004437530266119573838865204295857558100 : Int) * 7) * (9548615171910470827839778794777113651843493725044293 : Int) = (1385639622716526895260402664842174006693427249341599 : Int) * 7 * 1364087881701495832548539827825301950263356246434899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH4)) = N3.frac (1385639622716526895260402664842174006693427249341599) (9548615171910470827839778794777113651843493725044293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9548615171910470827839778794777113651843493725044293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9548615171910470827839778794777113651843493725044293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1385639622716526895260402664842174006693427249341599 : Int) * 9548615171910470827839778794777113651843493725044293 = (1385639622716526895260402664842174006693427249341599 : Int) * 9548615171910470827839778794777113651843493725044293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH4)) = q11EdgeEndpoint0082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 3 2 q11EdgeEndpoint0082F02LogH4 q11EdgeEndpoint0082F02LogH3 q11EdgeEndpoint0082F02LogH4_exact hBridge32
theorem q11EdgeEndpoint0082F02LogH2_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 2 4 = q11EdgeEndpoint0082F02LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH2 = N3.frac (35958102206007070937326527633687550740288708943727384721887104205005110440032) (177220506391383555275664392448203538493010969122767539437382552096102817850785) := by simp only [q11EdgeEndpoint0082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F02LogH3 = N3.frac (1385639622716526895260402664842174006693427249341599) (9548615171910470827839778794777113651843493725044293) := by simp only [q11EdgeEndpoint0082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9548615171910470827839778794777113651843493725044293 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35444101278276711055132878489640707698602193824553507887476510419220563570157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74189698288602389766025 : Int) * (1385639622716526895260402664842174006693427249341599 : Int) * (35444101278276711055132878489640707698602193824553507887476510419220563570157 : Int) = (102800185546071976438729828809368608337303023834775366882118757156909373975 : Int) * 3711962482532963470368649 * 9548615171910470827839778794777113651843493725044293 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH3) = N3.frac (102800185546071976438729828809368608337303023834775366882118757156909373975) (35444101278276711055132878489640707698602193824553507887476510419220563570157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35444101278276711055132878489640707698602193824553507887476510419220563570157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (177220506391383555275664392448203538493010969122767539437382552096102817850785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35444101278276711055132878489640707698602193824553507887476510419220563570157 + (102800185546071976438729828809368608337303023834775366882118757156909373975 : Int) * 5) * (177220506391383555275664392448203538493010969122767539437382552096102817850785 : Int) = (35958102206007070937326527633687550740288708943727384721887104205005110440032 : Int) * 5 * 35444101278276711055132878489640707698602193824553507887476510419220563570157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH3)) = N3.frac (35958102206007070937326527633687550740288708943727384721887104205005110440032) (177220506391383555275664392448203538493010969122767539437382552096102817850785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177220506391383555275664392448203538493010969122767539437382552096102817850785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (177220506391383555275664392448203538493010969122767539437382552096102817850785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35958102206007070937326527633687550740288708943727384721887104205005110440032 : Int) * 177220506391383555275664392448203538493010969122767539437382552096102817850785 = (35958102206007070937326527633687550740288708943727384721887104205005110440032 : Int) * 177220506391383555275664392448203538493010969122767539437382552096102817850785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH3)) = q11EdgeEndpoint0082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 2 3 q11EdgeEndpoint0082F02LogH3 q11EdgeEndpoint0082F02LogH2 q11EdgeEndpoint0082F02LogH3_exact hBridge32
theorem q11EdgeEndpoint0082F02LogH1_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 1 5 = q11EdgeEndpoint0082F02LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH1 = N3.frac (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191) (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893) := by simp only [q11EdgeEndpoint0082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F02LogH2 = N3.frac (35958102206007070937326527633687550740288708943727384721887104205005110440032) (177220506391383555275664392448203538493010969122767539437382552096102817850785) := by simp only [q11EdgeEndpoint0082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (177220506391383555275664392448203538493010969122767539437382552096102817850785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74189698288602389766025 : Int) * (35958102206007070937326527633687550740288708943727384721887104205005110440032 : Int) * (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) = (533544150738878521361889615658681135740798620629315934712333263028269595088522163835423232254702560 : Int) * 3711962482532963470368649 * 177220506391383555275664392448203538493010969122767539437382552096102817850785 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH2) = N3.frac (533544150738878521361889615658681135740798620629315934712333263028269595088522163835423232254702560) (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 + (533544150738878521361889615658681135740798620629315934712333263028269595088522163835423232254702560 : Int) * 3) * (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) = (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191 : Int) * 3 * 131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH2)) = N3.frac (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191) (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191 : Int) * 131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 = (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191 : Int) * 131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH2)) = q11EdgeEndpoint0082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 1 4 q11EdgeEndpoint0082F02LogH2 q11EdgeEndpoint0082F02LogH1 q11EdgeEndpoint0082F02LogH2_exact hBridge32
theorem q11EdgeEndpoint0082F02LogH0_exact : hsum (q11EdgeEndpoint0082F02LogY ^ 2) 0 6 = q11EdgeEndpoint0082F02LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge8 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F02LogH0 = N3.frac (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332) (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557) := by simp only [q11EdgeEndpoint0082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F02LogH1 = N3.frac (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191) (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893) := by simp only [q11EdgeEndpoint0082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74189698288602389766025 : Int) * (44389268874759479945487257120484529176351084777384318702223164345707769702104533228807324800376305191 : Int) * (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) = (3293226465070054717014973471069939632536647815160826666262675756607234605634068984486161230746130993160803075323960482935775 : Int) * 3711962482532963470368649 * 131567174172061804272376102514477544121830858470265008302532493248038500321048033194915704704364807893 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH1) = N3.frac (3293226465070054717014973471069939632536647815160826666262675756607234605634068984486161230746130993160803075323960482935775) (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 + (3293226465070054717014973471069939632536647815160826666262675756607234605634068984486161230746130993160803075323960482935775 : Int) * 1) * (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) = (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332 : Int) * 1 * 488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH1)) = N3.frac (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332) (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332 : Int) * 488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 = (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332 : Int) * 488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F02LogY ^ 2) * q11EdgeEndpoint0082F02LogH1)) = q11EdgeEndpoint0082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 0 5 q11EdgeEndpoint0082F02LogH1 q11EdgeEndpoint0082F02LogH0 q11EdgeEndpoint0082F02LogH1_exact hBridge32
theorem q11EdgeEndpoint0082F02LogP0_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F02LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F02LogP1_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F02LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP1 = N3.frac (74189698288602389766025) (3711962482532963470368649) := by simp only [q11EdgeEndpoint0082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge10 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (74189698288602389766025 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1 * 3711962482532963470368649 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogP0 * (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74189698288602389766025 : Int) * 3711962482532963470368649 = (74189698288602389766025 : Int) * 3711962482532963470368649 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02LogP0 * (q11EdgeEndpoint0082F02LogY ^ 2)) = q11EdgeEndpoint0082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 0 q11EdgeEndpoint0082F02LogP0 q11EdgeEndpoint0082F02LogP1 q11EdgeEndpoint0082F02LogP0_exact hBridge19
theorem q11EdgeEndpoint0082F02LogP2_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F02LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP2 = N3.frac (5504111332153852360930710199560611654244300625) (13778665471732281136853937654801029800639962085201) := by simp only [q11EdgeEndpoint0082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02LogP1 = N3.frac (74189698288602389766025) (3711962482532963470368649) := by simp only [q11EdgeEndpoint0082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge10 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge9.trans hBridge8
  have hInt11 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13778665471732281136853937654801029800639962085201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74189698288602389766025 : Int) * (74189698288602389766025 : Int) * (13778665471732281136853937654801029800639962085201 : Int) = (5504111332153852360930710199560611654244300625 : Int) * 3711962482532963470368649 * 3711962482532963470368649 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogP1 * (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (5504111332153852360930710199560611654244300625) (13778665471732281136853937654801029800639962085201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13778665471732281136853937654801029800639962085201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13778665471732281136853937654801029800639962085201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5504111332153852360930710199560611654244300625 : Int) * 13778665471732281136853937654801029800639962085201 = (5504111332153852360930710199560611654244300625 : Int) * 13778665471732281136853937654801029800639962085201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02LogP1 * (q11EdgeEndpoint0082F02LogY ^ 2)) = q11EdgeEndpoint0082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 1 q11EdgeEndpoint0082F02LogP1 q11EdgeEndpoint0082F02LogP2 q11EdgeEndpoint0082F02LogP1_exact hBridge19
theorem q11EdgeEndpoint0082F02LogP3_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F02LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP3 = N3.frac (408348359079371680191897578761969493165471635924525942451683511265625) (51145889290442584495141238801790342999425965114795826677455281990217263449) := by simp only [q11EdgeEndpoint0082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02LogP2 = N3.frac (5504111332153852360930710199560611654244300625) (13778665471732281136853937654801029800639962085201) := by simp only [q11EdgeEndpoint0082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge10 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge9.trans hBridge8
  have hInt11 : (13778665471732281136853937654801029800639962085201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51145889290442584495141238801790342999425965114795826677455281990217263449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5504111332153852360930710199560611654244300625 : Int) * (74189698288602389766025 : Int) * (51145889290442584495141238801790342999425965114795826677455281990217263449 : Int) = (408348359079371680191897578761969493165471635924525942451683511265625 : Int) * 13778665471732281136853937654801029800639962085201 * 3711962482532963470368649 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogP2 * (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (408348359079371680191897578761969493165471635924525942451683511265625) (51145889290442584495141238801790342999425965114795826677455281990217263449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51145889290442584495141238801790342999425965114795826677455281990217263449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51145889290442584495141238801790342999425965114795826677455281990217263449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (408348359079371680191897578761969493165471635924525942451683511265625 : Int) * 51145889290442584495141238801790342999425965114795826677455281990217263449 = (408348359079371680191897578761969493165471635924525942451683511265625 : Int) * 51145889290442584495141238801790342999425965114795826677455281990217263449 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02LogP2 * (q11EdgeEndpoint0082F02LogY ^ 2)) = q11EdgeEndpoint0082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 2 q11EdgeEndpoint0082F02LogP2 q11EdgeEndpoint0082F02LogP3 q11EdgeEndpoint0082F02LogP2_exact hBridge19
theorem q11EdgeEndpoint0082F02LogP4_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F02LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP4 = N3.frac (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625) (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401) := by simp only [q11EdgeEndpoint0082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02LogP3 = N3.frac (408348359079371680191897578761969493165471635924525942451683511265625) (51145889290442584495141238801790342999425965114795826677455281990217263449) := by simp only [q11EdgeEndpoint0082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge10 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge9.trans hBridge8
  have hInt11 : (51145889290442584495141238801790342999425965114795826677455281990217263449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (408348359079371680191897578761969493165471635924525942451683511265625 : Int) * (74189698288602389766025 : Int) * (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 : Int) = (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625 : Int) * 51145889290442584495141238801790342999425965114795826677455281990217263449 * 3711962482532963470368649 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogP3 * (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625) (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625 : Int) * 189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 = (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625 : Int) * 189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02LogP3 * (q11EdgeEndpoint0082F02LogY ^ 2)) = q11EdgeEndpoint0082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 3 q11EdgeEndpoint0082F02LogP3 q11EdgeEndpoint0082F02LogP4 q11EdgeEndpoint0082F02LogP3_exact hBridge19
theorem q11EdgeEndpoint0082F02LogP5_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F02LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP5 = N3.frac (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625) (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249) := by simp only [q11EdgeEndpoint0082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02LogP4 = N3.frac (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625) (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401) := by simp only [q11EdgeEndpoint0082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge10 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge9.trans hBridge8
  have hInt11 : (189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30295241556744455270531022701383041576177805540618497905292599885493680020968650295375390625 : Int) * (74189698288602389766025 : Int) * (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 : Int) = (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625 : Int) * 189851622181907365472404188332579428747230676003268410248964636721556277519549831450094811983210401 * 3711962482532963470368649 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogP4 * (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625) (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625 : Int) * 704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 = (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625 : Int) * 704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02LogP4 * (q11EdgeEndpoint0082F02LogY ^ 2)) = q11EdgeEndpoint0082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 4 q11EdgeEndpoint0082F02LogP4 q11EdgeEndpoint0082F02LogP5 q11EdgeEndpoint0082F02LogP4_exact hBridge19
theorem q11EdgeEndpoint0082F02LogP6_exact : (q11EdgeEndpoint0082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F02LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082F02LogP6 = N3.frac (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625) (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601) := by simp only [q11EdgeEndpoint0082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02LogP5 = N3.frac (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625) (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249) := by simp only [q11EdgeEndpoint0082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge10 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge9.trans hBridge8
  have hInt11 : (704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2247594830675200111510646140930817835698981455159397683998829109450835630540664158619929834514184978698136728515625 : Int) * (74189698288602389766025 : Int) * (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 : Int) = (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625 : Int) * 704722098787263099246213484816665671625013908743988936021326515600777035668429617702042868583383211061990681399850001118249 * 3711962482532963470368649 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02LogP5 * (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625) (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625 : Int) * 2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 = (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625 : Int) * 2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02LogP5 * (q11EdgeEndpoint0082F02LogY ^ 2)) = q11EdgeEndpoint0082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02LogY ^ 2) 5 q11EdgeEndpoint0082F02LogP5 q11EdgeEndpoint0082F02LogP6 q11EdgeEndpoint0082F02LogP5_exact hBridge19
def q11EdgeEndpoint0082F02LogPositive : QI := ⟨((3497635494127 : Rat) / 1099511627776), ((1748817747085 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082F02LogPositive_exact : logPos q11EdgeEndpoint0082F02LogArgument q11EdgeEndpoint0082F02LogK = q11EdgeEndpoint0082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082F02LogArgument q11EdgeEndpoint0082F02LogK q11EdgeEndpoint0082F02LogDown q11EdgeEndpoint0082F02LogUp q11EdgeEndpoint0082F02LogY q11EdgeEndpoint0082F02LogH0 q11EdgeEndpoint0082F02LogP6 q11EdgeEndpoint0082F02LogPositive
    q11EdgeEndpoint0082F02LogDown_exact q11EdgeEndpoint0082F02LogUp_exact q11EdgeEndpoint0082F02LogY_exact q11EdgeEndpoint0082F02LogH0_exact q11EdgeEndpoint0082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02LogDown = N3.frac (827133768381) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F02LogUp = N3.frac (413566884191) (549755813888) := by simp only [q11EdgeEndpoint0082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F02LogY = N3.frac (-272377859395) (1926645396157) := by simp only [q11EdgeEndpoint0082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F02LogH0 = N3.frac (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332) (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557) := by simp only [q11EdgeEndpoint0082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082F02LogP6 = N3.frac (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625) (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601) := by simp only [q11EdgeEndpoint0082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (827133768381 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926645396157 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-272377859395 : Int) * 1 < (0 : Int) * 1926645396157 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082F02LogY) = N3.frac (272377859395) (1926645396157) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272377859395) (1926645396157))
  have hInt18 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-272377859395 : Int) * (491665640924643382494640918449019250068671286574745159329041951067945720323855794052001869159030696259120345285420011257882332 : Int) * (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) = (-133918834813125073027642508426320626770852891789129688165682661088041389501863187336552242436075649880155633894535982969918790910950709140 : Int) * 1926645396157 * 488372414459573327777625944977949310436134638759584332662779275311338485718221725067515707928284565265959542210096050774946557 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0) = N3.frac (-133918834813125073027642508426320626770852891789129688165682661088041389501863187336552242436075649880155633894535982969918790910950709140) (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-133918834813125073027642508426320626770852891789129688165682661088041389501863187336552242436075649880155633894535982969918790910950709140 : Int) * (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) = (-267837669626250146055285016852641253541705783578259376331365322176082779003726374673104484872151299760311267789071965939837581821901418280 : Int) * 1 * 940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) = N3.frac (-267837669626250146055285016852641253541705783578259376331365322176082779003726374673104484872151299760311267789071965939837581821901418280) (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5039915528355743675153404355219834456714095831842636124410014959203040597288070098565538106492640241457888716294163932056433751764872569599032819005177988965357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (272377859395 : Int) * (166748382362815471721168226383531854749728474278941521454783380575373206352908160234870092913096315645751387775207125036743986289306640625 : Int) * (5039915528355743675153404355219834456714095831842636124410014959203040597288070098565538106492640241457888716294163932056433751764872569599032819005177988965357 : Int) = (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * 1926645396157 * 2615901991310209459280124566374981698912083407129185608315611815209968997481311795043457054860560071555991087557595020619918650316877170426271375601 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) = N3.frac (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875) (5039915528355743675153404355219834456714095831842636124410014959203040597288070098565538106492640241457888716294163932056433751764872569599032819005177988965357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1926645396157 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-272377859395 : Int) * (-272377859395 : Int) * (3711962482532963470368649 : Int) = (74189698288602389766025 : Int) * 1926645396157 * 1926645396157 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) = N3.frac (74189698288602389766025) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082F02LogY ^ 2) = (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogY) := pow_two q11EdgeEndpoint0082F02LogY
  have hBridge39 : (q11EdgeEndpoint0082F02LogY ^ 2) = N3.frac (74189698288602389766025) (3711962482532963470368649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3711962482532963470368649 - (74189698288602389766025 : Int) * 1) * (3711962482532963470368649 : Int) = (3637772784244361080602624 : Int) * 1 * 3711962482532963470368649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2)) = N3.frac (3637772784244361080602624) (3711962482532963470368649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5039915528355743675153404355219834456714095831842636124410014959203040597288070098565538106492640241457888716294163932056433751764872569599032819005177988965357 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3711962482532963470368649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4939184496130006657313965343001628479594047598943747717404148198506109231844798259257763192419248577764368662510827567813711475975005925443882805087883107500032 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3637772784244361080602624 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * 3711962482532963470368649 * (4939184496130006657313965343001628479594047598943747717404148198506109231844798259257763192419248577764368662510827567813711475975005925443882805087883107500032 : Int) = (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * 5039915528355743675153404355219834456714095831842636124410014959203040597288070098565538106492640241457888716294163932056433751764872569599032819005177988965357 * (3637772784244361080602624 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))) = N3.frac (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875) (4939184496130006657313965343001628479594047598943747717404148198506109231844798259257763192419248577764368662510827567813711475975005925443882805087883107500032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4939184496130006657313965343001628479594047598943747717404148198506109231844798259257763192419248577764368662510827567813711475975005925443882805087883107500032 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * (2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 : Int) = (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * 1 * 4939184496130006657313965343001628479594047598943747717404148198506109231844798259257763192419248577764368662510827567813711475975005925443882805087883107500032 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2)))) = N3.frac (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875) (2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeEndpoint0082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeEndpoint0082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((413566884191 : Int) * 1099511627776 - (827133768381 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082F02LogUp - q11EdgeEndpoint0082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (827133768381 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (827133768381 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (827133768381 : Int) = (1 : Int) * 1099511627776 * (827133768381 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F02LogUp - q11EdgeEndpoint0082F02LogDown) / q11EdgeEndpoint0082F02LogDown) = N3.frac (1) (827133768381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-267837669626250146055285016852641253541705783578259376331365322176082779003726374673104484872151299760311267789071965939837581821901418280 : Int) * 2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 - (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * 940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449) * (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) = (-162388764204125911691908286171742600103017558010510170387177908924173301230704262967083806420078460716281166130147209625227835728495118688630680896336296825214245 : Int) * 940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 * 2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) = N3.frac (-162388764204125911691908286171742600103017558010510170387177908924173301230704262967083806420078460716281166130147209625227835728495118688630680896336296825214245) (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-162388764204125911691908286171742600103017558010510170387177908924173301230704262967083806420078460716281166130147209625227835728495118688630680896336296825214245 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696) * (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 : Int) = (173066113450628860921370679056376849817577132537683072360659858535412938052489438836538690769197204869615494359473041756602362497805541475263793383774457154983633436915101517291 : Int) * 570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogK : Rat) * L2.lo)) = N3.frac (173066113450628860921370679056376849817577132537683072360659858535412938052489438836538690769197204869615494359473041756602362497805541475263793383774457154983633436915101517291) (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-267837669626250146055285016852641253541705783578259376331365322176082779003726374673104484872151299760311267789071965939837581821901418280 : Int) * 2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 + (45418567445562650432798957811035168876525105281577407740238363484541777399642739617801576343573934217051010128561488170260437706120571952196044921875 : Int) * 940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449) * (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) = (-162388764183142533532058341671789481594319309989555571747089146548183177300845961808448860716654132445550008521869642945832428193834796468402976654421724071307995 : Int) * 940920463928615249157314951163002633834691595540749443683730851570863106330503782166267738673310121992263144268104869070318096161768181449 * 2469592248065003328656982671500814239797023799471873858702074099253054615922399129628881596209624288882184331255413783906855737987502962721941402543941553750016 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) = N3.frac (-162388764183142533532058341671789481594319309989555571747089146548183177300845961808448860716654132445550008521869642945832428193834796468402976654421724071307995) (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (827133768381 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-162388764183142533532058341671789481594319309989555571747089146548183177300845961808448860716654132445550008521869642945832428193834796468402976654421724071307995 : Int) * 827133768381 + (1 : Int) * 570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696) * (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) = (-162388764182452831538123741108811764811485486676065333714347842519007400400619728248012383394139627404998457989257796021944190921334678597925019967086155193756379 : Int) * 570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 * 827133768381 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogUp - q11EdgeEndpoint0082F02LogDown) / q11EdgeEndpoint0082F02LogDown)) = N3.frac (-162388764182452831538123741108811764811485486676065333714347842519007400400619728248012383394139627404998457989257796021944190921334678597925019967086155193756379) (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-162388764182452831538123741108811764811485486676065333714347842519007400400619728248012383394139627404998457989257796021944190921334678597925019967086155193756379 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696) * (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 : Int) = (173066113452695766911650537083782198989800308189236062045698961937889812893882473800500168154463433002436011554651219557442985181307780989721312848899131718715943571796908128789 : Int) * 570475809303015768919762997116688089393112497678002861360179116927455616278074198944271648724423210731784580520000584082483675475113184388768463987650498916253696 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogUp - q11EdgeEndpoint0082F02LogDown) / q11EdgeEndpoint0082F02LogDown)) + ((q11EdgeEndpoint0082F02LogK : Rat) * L2.hi)) = N3.frac (173066113452695766911650537083782198989800308189236062045698961937889812893882473800500168154463433002436011554651219557442985181307780989721312848899131718715943571796908128789) (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3497635494127 : Int) * 54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 ≤ (173066113450628860921370679056376849817577132537683072360659858535412938052489438836538690769197204869615494359473041756602362497805541475263793383774457154983633436915101517291 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (173066113450628860921370679056376849817577132537683072360659858535412938052489438836538690769197204869615494359473041756602362497805541475263793383774457154983633436915101517291 : Int) * 1099511627776 < ((3497635494127 : Int)+1) * 54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogK : Rat) * L2.lo))) = N3.frac (3497635494127) 1099511627776 := root129_rdn_cert (3497635494127 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3497635494170 : Int)-1) * 54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 < (173066113452695766911650537083782198989800308189236062045698961937889812893882473800500168154463433002436011554651219557442985181307780989721312848899131718715943571796908128789 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (173066113452695766911650537083782198989800308189236062045698961937889812893882473800500168154463433002436011554651219557442985181307780989721312848899131718715943571796908128789 : Int) * 1099511627776 ≤ (3497635494170 : Int) * 54404812746335579769111919128102120341597795265007291923540031140084802272612972158839383003656693528345544864654596718071334407340353430630537413373041049600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogUp - q11EdgeEndpoint0082F02LogDown) / q11EdgeEndpoint0082F02LogDown)) + ((q11EdgeEndpoint0082F02LogK : Rat) * L2.hi))) = N3.frac (3497635494170) 1099511627776 := root129_rup_cert (3497635494170 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082F02LogPositive.lo = N3.frac (3497635494127) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082F02LogPositive.hi = N3.frac (1748817747085) (549755813888) := by simp only [q11EdgeEndpoint0082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3497635494127 : Int) * 1099511627776 = (3497635494127 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3497635494170 : Int) * 549755813888 = (1748817747085 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F02LogY * q11EdgeEndpoint0082F02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F02LogY) * q11EdgeEndpoint0082F02LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F02LogY ^ 2))))) + ((q11EdgeEndpoint0082F02LogUp - q11EdgeEndpoint0082F02LogDown) / q11EdgeEndpoint0082F02LogDown)) + ((q11EdgeEndpoint0082F02LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082F02LogValue : QI := ⟨((3497635494127 : Rat) / 1099511627776), ((1748817747085 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082F02LogValue_exact : logI q11EdgeEndpoint0082F02LogArgument = q11EdgeEndpoint0082F02LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082F02LogArgument q11EdgeEndpoint0082F02LogK q11EdgeEndpoint0082F02LogPositive q11EdgeEndpoint0082F02LogValue q11EdgeEndpoint0082F02LogK_exact q11EdgeEndpoint0082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02LogArgument = N3.frac (37613689) (1562500) := by simp only [q11EdgeEndpoint0082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (37613689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F02LogPositive.lo = N3.frac (3497635494127) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F02LogPositive.hi = N3.frac (1748817747085) (549755813888) := by simp only [q11EdgeEndpoint0082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F02LogValue.lo = N3.frac (3497635494127) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F02LogValue.hi = N3.frac (1748817747085) (549755813888) := by simp only [q11EdgeEndpoint0082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3497635494127 : Int) * 1099511627776 = (3497635494127 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F02LogPositive.lo = q11EdgeEndpoint0082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1748817747085 : Int) * 549755813888 = (1748817747085 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F02LogPositive.hi = q11EdgeEndpoint0082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082F02AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082F02AtanArgument = q11EdgeEndpoint0082F02AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F02AtanArgument = q11EdgeEndpoint0082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F02AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082F02AtanMagnitude = q11EdgeEndpoint0082F02AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082F02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F02AtanMagnitude = q11EdgeEndpoint0082F02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F02AtanIndex_exact : atIdx q11EdgeEndpoint0082F02AtanReduced = q11EdgeEndpoint0082F02AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082F02AtanIndex]
theorem q11EdgeEndpoint0082F02AtanRatio_exact : (q11EdgeEndpoint0082F02AtanReduced - (q11EdgeEndpoint0082F02AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082F02AtanReduced * ((q11EdgeEndpoint0082F02AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082F02AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F02AtanReduced - ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F02AtanReduced * ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082F02AtanReduced * ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F02AtanReduced - ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F02AtanReduced * ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082F02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F02AtanReduced - ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F02AtanReduced * ((q11EdgeEndpoint0082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082F02AtanDown_exact : rdn q11EdgeEndpoint0082F02AtanRatio = q11EdgeEndpoint0082F02AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082F02AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082F02AtanRatio) = q11EdgeEndpoint0082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082F02AtanUp_exact : rup q11EdgeEndpoint0082F02AtanRatio = q11EdgeEndpoint0082F02AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082F02AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082F02AtanRatio) = q11EdgeEndpoint0082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082F02AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082F02AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082F02AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082F02AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F02AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F02AtanH6_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082F02AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082F02AtanH5_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082F02AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH6)) = q11EdgeEndpoint0082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F02AtanDown ^ 2) 5 0 q11EdgeEndpoint0082F02AtanH6 q11EdgeEndpoint0082F02AtanH5 q11EdgeEndpoint0082F02AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082F02AtanH4_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082F02AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH5)) = q11EdgeEndpoint0082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F02AtanDown ^ 2) 4 1 q11EdgeEndpoint0082F02AtanH5 q11EdgeEndpoint0082F02AtanH4 q11EdgeEndpoint0082F02AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082F02AtanH3_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082F02AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH4)) = q11EdgeEndpoint0082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F02AtanDown ^ 2) 3 2 q11EdgeEndpoint0082F02AtanH4 q11EdgeEndpoint0082F02AtanH3 q11EdgeEndpoint0082F02AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082F02AtanH2_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082F02AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH3)) = q11EdgeEndpoint0082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F02AtanDown ^ 2) 2 3 q11EdgeEndpoint0082F02AtanH3 q11EdgeEndpoint0082F02AtanH2 q11EdgeEndpoint0082F02AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082F02AtanH1_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082F02AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH2)) = q11EdgeEndpoint0082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F02AtanDown ^ 2) 1 4 q11EdgeEndpoint0082F02AtanH2 q11EdgeEndpoint0082F02AtanH1 q11EdgeEndpoint0082F02AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082F02AtanH0_exact : hsum (-q11EdgeEndpoint0082F02AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082F02AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F02AtanDown ^ 2)) * q11EdgeEndpoint0082F02AtanH1)) = q11EdgeEndpoint0082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F02AtanDown ^ 2) 0 5 q11EdgeEndpoint0082F02AtanH1 q11EdgeEndpoint0082F02AtanH0 q11EdgeEndpoint0082F02AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082F02AtanP0_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F02AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F02AtanP1_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F02AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02AtanP0 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02AtanP0 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = q11EdgeEndpoint0082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02AtanDown ^ 2) 0 q11EdgeEndpoint0082F02AtanP0 q11EdgeEndpoint0082F02AtanP1 q11EdgeEndpoint0082F02AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082F02AtanP2_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F02AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02AtanP1 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02AtanP1 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = q11EdgeEndpoint0082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02AtanDown ^ 2) 1 q11EdgeEndpoint0082F02AtanP1 q11EdgeEndpoint0082F02AtanP2 q11EdgeEndpoint0082F02AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082F02AtanP3_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F02AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02AtanP2 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02AtanP2 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = q11EdgeEndpoint0082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02AtanDown ^ 2) 2 q11EdgeEndpoint0082F02AtanP2 q11EdgeEndpoint0082F02AtanP3 q11EdgeEndpoint0082F02AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082F02AtanP4_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F02AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02AtanP3 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02AtanP3 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = q11EdgeEndpoint0082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02AtanDown ^ 2) 3 q11EdgeEndpoint0082F02AtanP3 q11EdgeEndpoint0082F02AtanP4 q11EdgeEndpoint0082F02AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082F02AtanP5_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F02AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02AtanP4 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02AtanP4 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = q11EdgeEndpoint0082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02AtanDown ^ 2) 4 q11EdgeEndpoint0082F02AtanP4 q11EdgeEndpoint0082F02AtanP5 q11EdgeEndpoint0082F02AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082F02AtanP6_exact : (q11EdgeEndpoint0082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F02AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082F02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanDown) := pow_two q11EdgeEndpoint0082F02AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F02AtanP5 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F02AtanP5 * (q11EdgeEndpoint0082F02AtanDown ^ 2)) = q11EdgeEndpoint0082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F02AtanDown ^ 2) 5 q11EdgeEndpoint0082F02AtanP5 q11EdgeEndpoint0082F02AtanP6 q11EdgeEndpoint0082F02AtanP5_exact hBridge19
def q11EdgeEndpoint0082F02AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F02AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F02AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F02AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082F02AtanSeries_exact : atser q11EdgeEndpoint0082F02AtanRatio = q11EdgeEndpoint0082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082F02AtanRatio q11EdgeEndpoint0082F02AtanDown q11EdgeEndpoint0082F02AtanUp q11EdgeEndpoint0082F02AtanH0 q11EdgeEndpoint0082F02AtanP6 q11EdgeEndpoint0082F02AtanSeries
    q11EdgeEndpoint0082F02AtanDown_exact q11EdgeEndpoint0082F02AtanUp_exact q11EdgeEndpoint0082F02AtanH0_exact q11EdgeEndpoint0082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanH0) - ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanH0) + ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082F02AtanUp - q11EdgeEndpoint0082F02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanH0) + ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F02AtanUp - q11EdgeEndpoint0082F02AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082F02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082F02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanH0) - ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanH0) + ((q11EdgeEndpoint0082F02AtanDown * q11EdgeEndpoint0082F02AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F02AtanUp - q11EdgeEndpoint0082F02AtanDown)) = q11EdgeEndpoint0082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082F02AtanShifted_exact : atanS q11EdgeEndpoint0082F02AtanReduced = q11EdgeEndpoint0082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082F02AtanReduced q11EdgeEndpoint0082F02AtanRatio q11EdgeEndpoint0082F02AtanIndex q11EdgeEndpoint0082F02AtanSeries q11EdgeEndpoint0082F02AtanShifted
    q11EdgeEndpoint0082F02AtanIndex_exact q11EdgeEndpoint0082F02AtanRatio_exact q11EdgeEndpoint0082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082F02AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082F02AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082F02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082F02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082F02AtanSeries.lo) = q11EdgeEndpoint0082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082F02AtanSeries.hi) = q11EdgeEndpoint0082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082F02AtanPositive_exact : atanP q11EdgeEndpoint0082F02AtanMagnitude = q11EdgeEndpoint0082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082F02AtanMagnitude q11EdgeEndpoint0082F02AtanReduced q11EdgeEndpoint0082F02AtanShifted q11EdgeEndpoint0082F02AtanPositive
    q11EdgeEndpoint0082F02AtanReduced_exact q11EdgeEndpoint0082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082F02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F02AtanShifted.lo = q11EdgeEndpoint0082F02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F02AtanShifted.hi = q11EdgeEndpoint0082F02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082F02AtanValue_exact : atanI q11EdgeEndpoint0082F02AtanArgument = q11EdgeEndpoint0082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082F02AtanArgument q11EdgeEndpoint0082F02AtanMagnitude q11EdgeEndpoint0082F02AtanPositive q11EdgeEndpoint0082F02AtanValue
    q11EdgeEndpoint0082F02AtanMagnitude_exact q11EdgeEndpoint0082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082F02AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082F02AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082F02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082F02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082F02AtanPositive.lo) = q11EdgeEndpoint0082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082F02AtanPositive.hi) = q11EdgeEndpoint0082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082F02 : EV := ⟨⟨((398219442959 : Rat) / 137438953472), ((1592877771889 : Rat) / 549755813888)⟩, ⟨((3497635494127 : Rat) / 2199023255552), ((1748817747085 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082F02AtU_exact : edge q11EdgeEndpoint0082F02U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F02 := by
  refine q11Edge082_exact q11EdgeEndpoint0082F02U q11EdgeEndpoint0082Y q11EdgeEndpoint0082F02LogArgument q11EdgeEndpoint0082F02AtanArgument q11EdgeEndpoint0082F02LogValue q11EdgeEndpoint0082F02AtanValue q11EdgeEndpoint0082F02
    q11EdgeEndpoint0082F02LogArgument_exact q11EdgeEndpoint0082F02AtanArgument_exact q11EdgeEndpoint0082F02LogValue_exact q11EdgeEndpoint0082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F02U = N3.frac (6133) (1250) := by simp only [q11EdgeEndpoint0082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1250 ≤ (6133 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082F02LogValue.lo = N3.frac (3497635494127) (1099511627776) := by simp only [q11EdgeEndpoint0082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082F02LogValue.hi = N3.frac (1748817747085) (549755813888) := by simp only [q11EdgeEndpoint0082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3497635494127 : Int) * (2199023255552 : Int) = (3497635494127 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) = N3.frac (3497635494127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1748817747085 : Int) * (1099511627776 : Int) = (1748817747085 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) = N3.frac (1748817747085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082F02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082F02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3497635494127 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298612238575 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298612238575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (109951162777600 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6133 : Int) * (1298612238575 : Int) * (109951162777600 : Int) = (318575554367219 : Int) * 1250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) - (1 : Rat))) = N3.frac (318575554367219) (109951162777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109951162777600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (109951162777600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((318575554367219 : Int) * 1 + (0 : Int) * 109951162777600) * (109951162777600 : Int) = (318575554367219 : Int) * 109951162777600 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.lo)) = N3.frac (318575554367219) (109951162777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1748817747085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649306119309 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) - (1 : Rat)) = N3.frac (649306119309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6133 : Int) * (649306119309 : Int) * (1374389534720000 : Int) = (3982194429722097 : Int) * 1250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) - (1 : Rat))) = N3.frac (3982194429722097) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3982194429722097 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (3982194429722097 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.hi)) = N3.frac (3982194429722097) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109951162777600 : Nat) := by decide +kernel
  have hInt79 : (3185755543672 : Int) * 109951162777600 ≤ (318575554367219 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (318575554367219 : Int) * 1099511627776 < ((3185755543672 : Int)+1) * 109951162777600 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.lo))) = N3.frac (3185755543672) 1099511627776 := root129_rdn_cert (3185755543672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt83 : ((3185755543778 : Int)-1) * 1374389534720000 < (3982194429722097 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3982194429722097 : Int) * 1099511627776 ≤ (3185755543778 : Int) * 1374389534720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.hi))) = N3.frac (3185755543778) 1099511627776 := root129_rup_cert (3185755543778 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082F02.g.lo = N3.frac (398219442959) (137438953472) := by simp only [q11EdgeEndpoint0082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3185755543672 : Int) * 137438953472 = (398219442959 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.lo))) = q11EdgeEndpoint0082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082F02.g.hi = N3.frac (1592877771889) (549755813888) := by simp only [q11EdgeEndpoint0082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3185755543778 : Int) * 549755813888 = (1592877771889 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F02AtanValue.hi))) = q11EdgeEndpoint0082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082F02.l.lo = N3.frac (3497635494127) (2199023255552) := by simp only [q11EdgeEndpoint0082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3497635494127 : Int) * 2199023255552 = (3497635494127 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.lo) = q11EdgeEndpoint0082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082F02.l.hi = N3.frac (1748817747085) (1099511627776) := by simp only [q11EdgeEndpoint0082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1748817747085 : Int) * 1099511627776 = (1748817747085 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F02LogValue.hi) = q11EdgeEndpoint0082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082F02.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082F02AtanValue.lo = q11EdgeEndpoint0082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082F02.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082F02AtanValue.hi = q11EdgeEndpoint0082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082F02_exact : edge (q11EdgeEndpoint0082X + frequencyEdge 2) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F02 := by
  rw [q11EdgeEndpoint0082F02U_exact]
  exact q11EdgeEndpoint0082F02AtU_exact

end Li2Lean.P0.Q11Data
end
