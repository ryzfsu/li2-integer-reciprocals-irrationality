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

def q11EdgeEndpoint0082E2U : Rat := ((254 : Rat) / 625)
def q11EdgeEndpoint0082E2LogArgument : Rat := ((64516 : Rat) / 390625)
def q11EdgeEndpoint0082E2AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082E2U_exact : q11EdgeEndpoint0082X - 2 = q11EdgeEndpoint0082E2U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 1 - (2 : Int) * 625) * (625 : Int) = (254 : Int) * 625 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - (2 : Rat)) = N3.frac (254) (625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082E2U = N3.frac (254) (625) := by simp only [q11EdgeEndpoint0082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (254 : Int) * 625 = (254 : Int) * 625 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - (2 : Rat)) = q11EdgeEndpoint0082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082E2LogArgument_exact : q11EdgeEndpoint0082E2U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082E2LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082E2U = N3.frac (254) (625) := by simp only [q11EdgeEndpoint0082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254 : Int) * (254 : Int) * (390625 : Int) = (64516 : Int) * 625 * 625 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2U * q11EdgeEndpoint0082E2U) = N3.frac (64516) (390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2U ^ 2) = (q11EdgeEndpoint0082E2U * q11EdgeEndpoint0082E2U) := pow_two q11EdgeEndpoint0082E2U
  have hBridge8 : (q11EdgeEndpoint0082E2U ^ 2) = N3.frac (64516) (390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((64516 : Int) * 1 + (0 : Int) * 390625) * (390625 : Int) = (64516 : Int) * 390625 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082E2U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (64516) (390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082E2LogArgument = N3.frac (64516) (390625) := by simp only [q11EdgeEndpoint0082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64516 : Int) * 390625 = (64516 : Int) * 390625 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082E2U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082E2AtanArgument_exact : q11EdgeEndpoint0082E2U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082E2AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082E2U = N3.frac (254) (625) := by simp only [q11EdgeEndpoint0082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082E2U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082E2U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082E2AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082E2U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082E2AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082E2LogK : Int := -3
def q11EdgeEndpoint0082E2LogDown : Rat := ((1452771167797 : Rat) / 1099511627776)
def q11EdgeEndpoint0082E2LogUp : Rat := ((726385583899 : Rat) / 549755813888)
def q11EdgeEndpoint0082E2LogY : Rat := ((353259540021 : Rat) / 2552282795573)
theorem q11EdgeEndpoint0082E2LogK_exact : logRed q11EdgeEndpoint0082E2LogArgument = q11EdgeEndpoint0082E2LogK := by
  have hBridge1 : q11EdgeEndpoint0082E2LogArgument = N3.frac (64516) (390625) := by simp only [q11EdgeEndpoint0082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-66414 : Int) * 64516 + (10969 : Int) * 390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082E2LogArgument.num = (64516 : Int) ∧ q11EdgeEndpoint0082E2LogArgument.den = (390625 : Nat) := N3.canonical hInt2 (-66414) (10969) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 15 ≤ 64516 := by decide +kernel
  have hInt6 : (64516 : Nat) < 2 ^ (15 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 64516 = 15 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 18 ≤ 390625 := by decide +kernel
  have hInt9 : (390625 : Nat) < 2 ^ (18 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 390625 = 18 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64516 : Int) * 8 * (390625 : Int) = (516128 : Int) * 390625 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpoint0082E2LogArgument / pow2z (-3 : Int)) = N3.frac (516128) (390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (390625 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (516128 : Int) * 3 ≤ (4 : Int) * 390625 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (390625 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 390625 ≤ (516128 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (15 : Int) - 18 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64516 : Int) - (Nat.log2 390625 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpoint0082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeEndpoint0082E2LogDown_exact : rdn (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK) = q11EdgeEndpoint0082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpoint0082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeEndpoint0082E2LogK]
  have hBridge9 : pow2z q11EdgeEndpoint0082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpoint0082E2LogArgument = N3.frac (64516) (390625) := by simp only [q11EdgeEndpoint0082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (64516 : Int) * 8 * (390625 : Int) = (516128 : Int) * 390625 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK) = N3.frac (516128) (390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (390625 : Nat) := by decide +kernel
  have hInt18 : (1452771167797 : Int) * 390625 ≤ (516128 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (516128 : Int) * 1099511627776 < ((1452771167797 : Int)+1) * 390625 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK)) = N3.frac (1452771167797) 1099511627776 := root129_rdn_cert (1452771167797 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpoint0082E2LogDown = N3.frac (1452771167797) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1452771167797 : Int) * 1099511627776 = (1452771167797 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK)) = q11EdgeEndpoint0082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpoint0082E2LogUp_exact : rup (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK) = q11EdgeEndpoint0082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeEndpoint0082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeEndpoint0082E2LogK]
  have hBridge16 : pow2z q11EdgeEndpoint0082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpoint0082E2LogArgument = N3.frac (64516) (390625) := by simp only [q11EdgeEndpoint0082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64516 : Int) * 8 * (390625 : Int) = (516128 : Int) * 390625 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK) = N3.frac (516128) (390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (390625 : Nat) := by decide +kernel
  have hInt25 : ((1452771167798 : Int)-1) * 390625 < (516128 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (516128 : Int) * 1099511627776 ≤ (1452771167798 : Int) * 390625 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK)) = N3.frac (1452771167798) 1099511627776 := root129_rup_cert (1452771167798 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpoint0082E2LogUp = N3.frac (726385583899) (549755813888) := by simp only [q11EdgeEndpoint0082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1452771167798 : Int) * 549755813888 = (726385583899 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpoint0082E2LogArgument / pow2z q11EdgeEndpoint0082E2LogK)) = q11EdgeEndpoint0082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpoint0082E2LogY_exact : logCoordinate q11EdgeEndpoint0082E2LogDown = q11EdgeEndpoint0082E2LogY := by
  have hBridge1 : q11EdgeEndpoint0082E2LogDown = N3.frac (1452771167797) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1452771167797 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353259540021 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082E2LogDown - (1 : Rat)) = N3.frac (353259540021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1452771167797 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552282795573 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082E2LogDown + (1 : Rat)) = N3.frac (2552282795573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (353259540021 : Int) * 1099511627776 * (2552282795573 : Int) = (353259540021 : Int) * 1099511627776 * (2552282795573 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082E2LogDown - (1 : Rat)) / (q11EdgeEndpoint0082E2LogDown + (1 : Rat))) = N3.frac (353259540021) (2552282795573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082E2LogDown = ((q11EdgeEndpoint0082E2LogDown - (1 : Rat)) / (q11EdgeEndpoint0082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082E2LogDown = N3.frac (353259540021) (2552282795573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (353259540021 : Int) * 2552282795573 = (353259540021 : Int) * 2552282795573 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082E2LogDown = q11EdgeEndpoint0082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082E2LogH0 : Rat := ((649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204 : Rat) / 645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695)
def q11EdgeEndpoint0082E2LogH1 : Rat := ((100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847 : Rat) / 297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365)
def q11EdgeEndpoint0082E2LogH2 : Rat := ((3082879850459675754465401124126814448660555019755840402388595136652178188704 : Rat) / 15203215357868459862134373390077997881693510464538181803671700638285905090895)
def q11EdgeEndpoint0082E2LogH3 : Rat := ((67691320699486399776868361649254886688822780235905 : Rat) / 466775289666182517595872106480426961863039029914651)
def q11EdgeEndpoint0082E2LogH4 : Rat := ((72778752877899845698505588 : Rat) / 644900599389214882731434571)
def q11EdgeEndpoint0082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082E2LogP1 : Rat := ((124792302615848500680441 : Rat) / 6514147468577928108398329)
def q11EdgeEndpoint0082E2LogP2 : Rat := ((15573118792165508545590973320711138839999954481 : Rat) / 42434117242380228872352009680038814714821729992241)
def q11EdgeEndpoint0082E2LogP3 : Rat := ((1943405352984475235478498224711400626255645264802925252620537527006121 : Rat) / 276422097415790179311534061637781779667154735718876032794030920696107365289)
def q11EdgeEndpoint0082E2LogP4 : Rat := ((242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361 : Rat) / 1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081)
def q11EdgeEndpoint0082E2LogP5 : Rat := ((30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201 : Rat) / 11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649)
def q11EdgeEndpoint0082E2LogP6 : Rat := ((3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641 : Rat) / 76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521)
theorem q11EdgeEndpoint0082E2LogH6_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 6 0 = q11EdgeEndpoint0082E2LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082E2LogH5_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 5 1 = q11EdgeEndpoint0082E2LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124792302615848500680441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6514147468577928108398329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH6)) = q11EdgeEndpoint0082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 5 0 q11EdgeEndpoint0082E2LogH6 q11EdgeEndpoint0082E2LogH5 q11EdgeEndpoint0082E2LogH6_exact hBridge32
theorem q11EdgeEndpoint0082E2LogH4_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 4 2 = q11EdgeEndpoint0082E2LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH4 = N3.frac (72778752877899845698505588) (644900599389214882731434571) := by simp only [q11EdgeEndpoint0082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71655622154357209192381619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124792302615848500680441 : Int) * (1 : Int) * (71655622154357209192381619 : Int) = (124792302615848500680441 : Int) * 6514147468577928108398329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH5) = N3.frac (124792302615848500680441) (71655622154357209192381619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71655622154357209192381619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (644900599389214882731434571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71655622154357209192381619 + (124792302615848500680441 : Int) * 9) * (644900599389214882731434571 : Int) = (72778752877899845698505588 : Int) * 9 * 71655622154357209192381619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH5)) = N3.frac (72778752877899845698505588) (644900599389214882731434571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644900599389214882731434571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (644900599389214882731434571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72778752877899845698505588 : Int) * 644900599389214882731434571 = (72778752877899845698505588 : Int) * 644900599389214882731434571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH5)) = q11EdgeEndpoint0082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 4 1 q11EdgeEndpoint0082E2LogH5 q11EdgeEndpoint0082E2LogH4 q11EdgeEndpoint0082E2LogH5_exact hBridge32
theorem q11EdgeEndpoint0082E2LogH3_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 3 3 = q11EdgeEndpoint0082E2LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH3 = N3.frac (67691320699486399776868361649254886688822780235905) (466775289666182517595872106480426961863039029914651) := by simp only [q11EdgeEndpoint0082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E2LogH4 = N3.frac (72778752877899845698505588) (644900599389214882731434571) := by simp only [q11EdgeEndpoint0082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (644900599389214882731434571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (466775289666182517595872106480426961863039029914651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124792302615848500680441 : Int) * (72778752877899845698505588 : Int) * (466775289666182517595872106480426961863039029914651 : Int) = (1009136461460325834600917866336749279817204533812 : Int) * 6514147468577928108398329 * 644900599389214882731434571 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH4) = N3.frac (1009136461460325834600917866336749279817204533812) (466775289666182517595872106480426961863039029914651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (466775289666182517595872106480426961863039029914651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (466775289666182517595872106480426961863039029914651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 466775289666182517595872106480426961863039029914651 + (1009136461460325834600917866336749279817204533812 : Int) * 7) * (466775289666182517595872106480426961863039029914651 : Int) = (67691320699486399776868361649254886688822780235905 : Int) * 7 * 466775289666182517595872106480426961863039029914651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH4)) = N3.frac (67691320699486399776868361649254886688822780235905) (466775289666182517595872106480426961863039029914651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466775289666182517595872106480426961863039029914651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (466775289666182517595872106480426961863039029914651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67691320699486399776868361649254886688822780235905 : Int) * 466775289666182517595872106480426961863039029914651 = (67691320699486399776868361649254886688822780235905 : Int) * 466775289666182517595872106480426961863039029914651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH4)) = q11EdgeEndpoint0082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 3 2 q11EdgeEndpoint0082E2LogH4 q11EdgeEndpoint0082E2LogH3 q11EdgeEndpoint0082E2LogH4_exact hBridge32
theorem q11EdgeEndpoint0082E2LogH2_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 2 4 = q11EdgeEndpoint0082E2LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH2 = N3.frac (3082879850459675754465401124126814448660555019755840402388595136652178188704) (15203215357868459862134373390077997881693510464538181803671700638285905090895) := by simp only [q11EdgeEndpoint0082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E2LogH3 = N3.frac (67691320699486399776868361649254886688822780235905) (466775289666182517595872106480426961863039029914651) := by simp only [q11EdgeEndpoint0082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (466775289666182517595872106480426961863039029914651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3040643071573691972426874678015599576338702092907636360734340127657181018179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124792302615848500680441 : Int) * (67691320699486399776868361649254886688822780235905 : Int) * (3040643071573691972426874678015599576338702092907636360734340127657181018179 : Int) = (8447355777196756407705289222242974464370585369640808330851001798999434105 : Int) * 6514147468577928108398329 * 466775289666182517595872106480426961863039029914651 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH3) = N3.frac (8447355777196756407705289222242974464370585369640808330851001798999434105) (3040643071573691972426874678015599576338702092907636360734340127657181018179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3040643071573691972426874678015599576338702092907636360734340127657181018179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15203215357868459862134373390077997881693510464538181803671700638285905090895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3040643071573691972426874678015599576338702092907636360734340127657181018179 + (8447355777196756407705289222242974464370585369640808330851001798999434105 : Int) * 5) * (15203215357868459862134373390077997881693510464538181803671700638285905090895 : Int) = (3082879850459675754465401124126814448660555019755840402388595136652178188704 : Int) * 5 * 3040643071573691972426874678015599576338702092907636360734340127657181018179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH3)) = N3.frac (3082879850459675754465401124126814448660555019755840402388595136652178188704) (15203215357868459862134373390077997881693510464538181803671700638285905090895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15203215357868459862134373390077997881693510464538181803671700638285905090895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15203215357868459862134373390077997881693510464538181803671700638285905090895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3082879850459675754465401124126814448660555019755840402388595136652178188704 : Int) * 15203215357868459862134373390077997881693510464538181803671700638285905090895 = (3082879850459675754465401124126814448660555019755840402388595136652178188704 : Int) * 15203215357868459862134373390077997881693510464538181803671700638285905090895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH3)) = q11EdgeEndpoint0082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 2 3 q11EdgeEndpoint0082E2LogH3 q11EdgeEndpoint0082E2LogH2 q11EdgeEndpoint0082E2LogH3_exact hBridge32
theorem q11EdgeEndpoint0082E2LogH1_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 1 5 = q11EdgeEndpoint0082E2LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH1 = N3.frac (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847) (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365) := by simp only [q11EdgeEndpoint0082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E2LogH2 = N3.frac (3082879850459675754465401124126814448660555019755840402388595136652178188704) (15203215357868459862134373390077997881693510464538181803671700638285905090895) := by simp only [q11EdgeEndpoint0082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15203215357868459862134373390077997881693510464538181803671700638285905090895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (99035986837703907181327600986024811227060590850894417942577528649529155330643684439656301665611114455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124792302615848500680441 : Int) * (3082879850459675754465401124126814448660555019755840402388595136652178188704 : Int) * (99035986837703907181327600986024811227060590850894417942577528649529155330643684439656301665611114455 : Int) = (384719675226865629256857657833690729211215971800890370103820481896926420738799579232820122899938464 : Int) * 6514147468577928108398329 * 15203215357868459862134373390077997881693510464538181803671700638285905090895 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH2) = N3.frac (384719675226865629256857657833690729211215971800890370103820481896926420738799579232820122899938464) (99035986837703907181327600986024811227060590850894417942577528649529155330643684439656301665611114455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99035986837703907181327600986024811227060590850894417942577528649529155330643684439656301665611114455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 99035986837703907181327600986024811227060590850894417942577528649529155330643684439656301665611114455 + (384719675226865629256857657833690729211215971800890370103820481896926420738799579232820122899938464 : Int) * 3) * (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 : Int) = (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847 : Int) * 3 * 99035986837703907181327600986024811227060590850894417942577528649529155330643684439656301665611114455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH2)) = N3.frac (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847) (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847 : Int) * 297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 = (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847 : Int) * 297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH2)) = q11EdgeEndpoint0082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 1 4 q11EdgeEndpoint0082E2LogH2 q11EdgeEndpoint0082E2LogH1 q11EdgeEndpoint0082E2LogH2_exact hBridge32
theorem q11EdgeEndpoint0082E2LogH0_exact : hsum (q11EdgeEndpoint0082E2LogY ^ 2) 0 6 = q11EdgeEndpoint0082E2LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge8 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082E2LogH0 = N3.frac (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204) (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695) := by simp only [q11EdgeEndpoint0082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082E2LogH1 = N3.frac (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847) (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365) := by simp only [q11EdgeEndpoint0082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (124792302615848500680441 : Int) * (100190145863384504069098173959525883414694238766297089052888990095219934592860083177354762034310929847 : Int) * (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) = (4167653000569826962277054329343637312965873760363976766084297397467919207675111247368705157957778647779141369089580972007509 : Int) * 6514147468577928108398329 * 297107960513111721543982802958074433681181772552683253827732585948587465991931053318968904996833343365 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH1) = N3.frac (4167653000569826962277054329343637312965873760363976766084297397467919207675111247368705157957778647779141369089580972007509) (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 + (4167653000569826962277054329343637312965873760363976766084297397467919207675111247368705157957778647779141369089580972007509 : Int) * 1) * (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) = (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204 : Int) * 1 * 645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH1)) = N3.frac (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204) (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204 : Int) * 645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 = (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204 : Int) * 645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082E2LogY ^ 2) * q11EdgeEndpoint0082E2LogH1)) = q11EdgeEndpoint0082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 0 5 q11EdgeEndpoint0082E2LogH1 q11EdgeEndpoint0082E2LogH0 q11EdgeEndpoint0082E2LogH1_exact hBridge32
theorem q11EdgeEndpoint0082E2LogP0_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082E2LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082E2LogP1_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082E2LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP1 = N3.frac (124792302615848500680441) (6514147468577928108398329) := by simp only [q11EdgeEndpoint0082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge10 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (124792302615848500680441 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 1 * 6514147468577928108398329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2LogP0 * (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (124792302615848500680441 : Int) * 6514147468577928108398329 = (124792302615848500680441 : Int) * 6514147468577928108398329 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2LogP0 * (q11EdgeEndpoint0082E2LogY ^ 2)) = q11EdgeEndpoint0082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 0 q11EdgeEndpoint0082E2LogP0 q11EdgeEndpoint0082E2LogP1 q11EdgeEndpoint0082E2LogP0_exact hBridge19
theorem q11EdgeEndpoint0082E2LogP2_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082E2LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP2 = N3.frac (15573118792165508545590973320711138839999954481) (42434117242380228872352009680038814714821729992241) := by simp only [q11EdgeEndpoint0082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2LogP1 = N3.frac (124792302615848500680441) (6514147468577928108398329) := by simp only [q11EdgeEndpoint0082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge10 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge9.trans hBridge8
  have hInt11 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42434117242380228872352009680038814714821729992241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (124792302615848500680441 : Int) * (124792302615848500680441 : Int) * (42434117242380228872352009680038814714821729992241 : Int) = (15573118792165508545590973320711138839999954481 : Int) * 6514147468577928108398329 * 6514147468577928108398329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2LogP1 * (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (15573118792165508545590973320711138839999954481) (42434117242380228872352009680038814714821729992241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42434117242380228872352009680038814714821729992241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42434117242380228872352009680038814714821729992241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15573118792165508545590973320711138839999954481 : Int) * 42434117242380228872352009680038814714821729992241 = (15573118792165508545590973320711138839999954481 : Int) * 42434117242380228872352009680038814714821729992241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2LogP1 * (q11EdgeEndpoint0082E2LogY ^ 2)) = q11EdgeEndpoint0082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 1 q11EdgeEndpoint0082E2LogP1 q11EdgeEndpoint0082E2LogP2 q11EdgeEndpoint0082E2LogP1_exact hBridge19
theorem q11EdgeEndpoint0082E2LogP3_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082E2LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP3 = N3.frac (1943405352984475235478498224711400626255645264802925252620537527006121) (276422097415790179311534061637781779667154735718876032794030920696107365289) := by simp only [q11EdgeEndpoint0082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2LogP2 = N3.frac (15573118792165508545590973320711138839999954481) (42434117242380228872352009680038814714821729992241) := by simp only [q11EdgeEndpoint0082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge10 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge9.trans hBridge8
  have hInt11 : (42434117242380228872352009680038814714821729992241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (276422097415790179311534061637781779667154735718876032794030920696107365289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15573118792165508545590973320711138839999954481 : Int) * (124792302615848500680441 : Int) * (276422097415790179311534061637781779667154735718876032794030920696107365289 : Int) = (1943405352984475235478498224711400626255645264802925252620537527006121 : Int) * 42434117242380228872352009680038814714821729992241 * 6514147468577928108398329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2LogP2 * (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (1943405352984475235478498224711400626255645264802925252620537527006121) (276422097415790179311534061637781779667154735718876032794030920696107365289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276422097415790179311534061637781779667154735718876032794030920696107365289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (276422097415790179311534061637781779667154735718876032794030920696107365289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1943405352984475235478498224711400626255645264802925252620537527006121 : Int) * 276422097415790179311534061637781779667154735718876032794030920696107365289 = (1943405352984475235478498224711400626255645264802925252620537527006121 : Int) * 276422097415790179311534061637781779667154735718876032794030920696107365289 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2LogP2 * (q11EdgeEndpoint0082E2LogY ^ 2)) = q11EdgeEndpoint0082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 2 q11EdgeEndpoint0082E2LogP2 q11EdgeEndpoint0082E2LogP3 q11EdgeEndpoint0082E2LogP2_exact hBridge19
theorem q11EdgeEndpoint0082E2LogP4_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082E2LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP4 = N3.frac (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361) (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081) := by simp only [q11EdgeEndpoint0082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2LogP3 = N3.frac (1943405352984475235478498224711400626255645264802925252620537527006121) (276422097415790179311534061637781779667154735718876032794030920696107365289) := by simp only [q11EdgeEndpoint0082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge10 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge9.trans hBridge8
  have hInt11 : (276422097415790179311534061637781779667154735718876032794030920696107365289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1943405352984475235478498224711400626255645264802925252620537527006121 : Int) * (124792302615848500680441 : Int) * (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 : Int) = (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361 : Int) * 276422097415790179311534061637781779667154735718876032794030920696107365289 * 6514147468577928108398329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2LogP3 * (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361) (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361 : Int) * 1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 = (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361 : Int) * 1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2LogP3 * (q11EdgeEndpoint0082E2LogY ^ 2)) = q11EdgeEndpoint0082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 3 q11EdgeEndpoint0082E2LogP3 q11EdgeEndpoint0082E2LogP4 q11EdgeEndpoint0082E2LogP3_exact hBridge19
theorem q11EdgeEndpoint0082E2LogP5_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082E2LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP5 = N3.frac (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201) (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649) := by simp only [q11EdgeEndpoint0082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2LogP4 = N3.frac (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361) (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081) := by simp only [q11EdgeEndpoint0082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge10 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge9.trans hBridge8
  have hInt11 : (1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242522028914898507747186143811338197440087432189606524999450242538727374699342284082071979361 : Int) * (124792302615848500680441 : Int) * (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 : Int) = (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201 : Int) * 1800654306140071039660501836109542022310192560925353053501409611809621006011703353448296393920202081 * 6514147468577928108398329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2LogP4 * (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201) (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201 : Int) * 11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 = (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201 : Int) * 11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2LogP4 * (q11EdgeEndpoint0082E2LogY ^ 2)) = q11EdgeEndpoint0082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 4 q11EdgeEndpoint0082E2LogP4 q11EdgeEndpoint0082E2LogP5 q11EdgeEndpoint0082E2LogP4_exact hBridge19
theorem q11EdgeEndpoint0082E2LogP6_exact : (q11EdgeEndpoint0082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082E2LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082E2LogP6 = N3.frac (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641) (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521) := by simp only [q11EdgeEndpoint0082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2LogP5 = N3.frac (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201) (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649) := by simp only [q11EdgeEndpoint0082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge10 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge9.trans hBridge8
  have hInt11 : (11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30264882423357574767354998433945368756079016511522358116053370958518099408409849617361809440468747526591948208378201 : Int) * (124792302615848500680441 : Int) * (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 : Int) = (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641 : Int) * 11729727690126289353371422483349379280901782118920225470528336669243432963085061891696243893988079975831712453943832922722649 * 6514147468577928108398329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2LogP5 * (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641) (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641 : Int) * 76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 = (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641 : Int) * 76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2LogP5 * (q11EdgeEndpoint0082E2LogY ^ 2)) = q11EdgeEndpoint0082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2LogY ^ 2) 5 q11EdgeEndpoint0082E2LogP5 q11EdgeEndpoint0082E2LogP6 q11EdgeEndpoint0082E2LogP5_exact hBridge19
def q11EdgeEndpoint0082E2LogPositive : QI := ⟨((-1980038764317 : Rat) / 1099511627776), ((-1980038764285 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082E2LogPositive_exact : logPos q11EdgeEndpoint0082E2LogArgument q11EdgeEndpoint0082E2LogK = q11EdgeEndpoint0082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082E2LogArgument q11EdgeEndpoint0082E2LogK q11EdgeEndpoint0082E2LogDown q11EdgeEndpoint0082E2LogUp q11EdgeEndpoint0082E2LogY q11EdgeEndpoint0082E2LogH0 q11EdgeEndpoint0082E2LogP6 q11EdgeEndpoint0082E2LogPositive
    q11EdgeEndpoint0082E2LogDown_exact q11EdgeEndpoint0082E2LogUp_exact q11EdgeEndpoint0082E2LogY_exact q11EdgeEndpoint0082E2LogH0_exact q11EdgeEndpoint0082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2LogDown = N3.frac (1452771167797) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082E2LogUp = N3.frac (726385583899) (549755813888) := by simp only [q11EdgeEndpoint0082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082E2LogY = N3.frac (353259540021) (2552282795573) := by simp only [q11EdgeEndpoint0082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082E2LogH0 = N3.frac (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204) (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695) := by simp only [q11EdgeEndpoint0082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082E2LogP6 = N3.frac (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641) (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521) := by simp only [q11EdgeEndpoint0082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1452771167797 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2552282795573 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2552282795573 ≤ (353259540021 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpoint0082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (353259540021 : Int) * (649302675957515741397705290913559497762563890300976377645142814205856732177353515290662119327302177318523326336000391721753204 : Int) * (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) = (229372364643156426544020158693042019051419098561347218414109937711214413613198092604686690390091781106413329464414373672502353064722977284 : Int) * 2552282795573 * 645135022956945914435428236584215860449598016540612400879058516808388812969678404043293414169344398670744184966910810749745695 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0) = N3.frac (229372364643156426544020158693042019051419098561347218414109937711214413613198092604686690390091781106413329464414373672502353064722977284) (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (229372364643156426544020158693042019051419098561347218414109937711214413613198092604686690390091781106413329464414373672502353064722977284 : Int) * (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) = (458744729286312853088040317386084038102838197122694436828219875422428827226396185209373380780183562212826658928828747345004706129445954568 : Int) * 1 * 1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) = N3.frac (458744729286312853088040317386084038102838197122694436828219875422428827226396185209373380780183562212826658928828747345004706129445954568) (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (195017825174920546182956461490957198768159723159188346948095616713084435986231133710363721535392351672804392787454719308275224513476037882831072128760868087862533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (353259540021 : Int) * (3776824366008712788049938950923713794631383884139233455622122353124499437432708825129506718597077747586019870200647841357856349405571466641 : Int) * (195017825174920546182956461490957198768159723159188346948095616713084435986231133710363721535392351672804392787454719308275224513476037882831072128760868087862533 : Int) = (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * 2552282795573 * 76409175939744595727481996421603435530967858363807904016229395814966888175201254211320028458016532359362207644995771061369650338966935769593282053521 := by decide +kernel
  have hBridge31 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) = N3.frac (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461) (195017825174920546182956461490957198768159723159188346948095616713084435986231133710363721535392351672804392787454719308275224513476037882831072128760868087862533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2552282795573 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (353259540021 : Int) * (353259540021 : Int) * (6514147468577928108398329 : Int) = (124792302615848500680441 : Int) * 2552282795573 * 2552282795573 := by decide +kernel
  have hBridge36 : (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) = N3.frac (124792302615848500680441) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpoint0082E2LogY ^ 2) = (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogY) := pow_two q11EdgeEndpoint0082E2LogY
  have hBridge38 : (q11EdgeEndpoint0082E2LogY ^ 2) = N3.frac (124792302615848500680441) (6514147468577928108398329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6514147468577928108398329 - (124792302615848500680441 : Int) * 1) * (6514147468577928108398329 : Int) = (6389355165962079607717888 : Int) * 1 * 6514147468577928108398329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2)) = N3.frac (6389355165962079607717888) (6514147468577928108398329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195017825174920546182956461490957198768159723159188346948095616713084435986231133710363721535392351672804392787454719308275224513476037882831072128760868087862533 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6514147468577928108398329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (191281845359894013670676067572083903119055489229656906375872643786057443420058912565097390633088861050875090893550977777234415186504551153138279381365659613003776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6389355165962079607717888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * 6514147468577928108398329 * (191281845359894013670676067572083903119055489229656906375872643786057443420058912565097390633088861050875090893550977777234415186504551153138279381365659613003776 : Int) = (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * 195017825174920546182956461490957198768159723159188346948095616713084435986231133710363721535392351672804392787454719308275224513476037882831072128760868087862533 * (6389355165962079607717888 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))) = N3.frac (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461) (191281845359894013670676067572083903119055489229656906375872643786057443420058912565097390633088861050875090893550977777234415186504551153138279381365659613003776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (191281845359894013670676067572083903119055489229656906375872643786057443420058912565097390633088861050875090893550977777234415186504551153138279381365659613003776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * (95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 : Int) = (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * 1 * 191281845359894013670676067572083903119055489229656906375872643786057443420058912565097390633088861050875090893550977777234415186504551153138279381365659613003776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2)))) = N3.frac (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461) (95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeEndpoint0082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeEndpoint0082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeEndpoint0082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeEndpoint0082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((726385583899 : Int) * 1099511627776 - (1452771167797 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeEndpoint0082E2LogUp - q11EdgeEndpoint0082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1452771167797 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1452771167797 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1452771167797 : Int) = (1 : Int) * 1099511627776 * (1452771167797 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpoint0082E2LogUp - q11EdgeEndpoint0082E2LogDown) / q11EdgeEndpoint0082E2LogDown) = N3.frac (1) (1452771167797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((458744729286312853088040317386084038102838197122694436828219875422428827226396185209373380780183562212826658928828747345004706129445954568 : Int) * 95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 - (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * 1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235) * (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) = (1465541502888308412333991743512284032736601727431504835282663402260481286865691888469518212978116688384592115054767365134000497421497490361284014826775185777785837 : Int) * 1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 * 95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) = N3.frac (1465541502888308412333991743512284032736601727431504835282663402260481286865691888469518212978116688384592115054767365134000497421497490361284014826775185777785837) (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpoint0082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1465541502888308412333991743512284032736601727431504835282663402260481286865691888469518212978116688384592115054767365134000497421497490361284014826775185777785837 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840) * (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 : Int) = (-903400652017745589297505383504300975955507341283118907808256687284488998009276612270762226932297266957270343976970461547828226679720501826483537696743981755603382504488611490211 : Int) * 5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogK : Rat) * L2.hi)) = N3.frac (-903400652017745589297505383504300975955507341283118907808256687284488998009276612270762226932297266957270343976970461547828226679720501826483537696743981755603382504488611490211) (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((458744729286312853088040317386084038102838197122694436828219875422428827226396185209373380780183562212826658928828747345004706129445954568 : Int) * 95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 + (1334199238276342827184821899380442428152535130161697968052605258856542803413351988705276869166232771547012122477246981414282914045606433080242005939461 : Int) * 1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235) * (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) = (1465541503035070328544389454502614441668450394528283699600450178746267865339911596844986931735697143992877719924938698606497665377068610906300722465601806431126547 : Int) * 1646567019914605451313415635662584088754385670320350113005034833951969609144189837154381941638034051475995593575680524562116882533421808235 * 95640922679947006835338033786041951559527744614828453187936321893028721710029456282548695316544430525437545446775488888617207593252275576569139690682829806501888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) = N3.frac (1465541503035070328544389454502614441668450394528283699600450178746267865339911596844986931735697143992877719924938698606497665377068610906300722465601806431126547) (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1452771167797 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1465541503035070328544389454502614441668450394528283699600450178746267865339911596844986931735697143992877719924938698606497665377068610906300722465601806431126547 : Int) * 1452771167797 + (1 : Int) * 5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840) * (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) = (1465541503038691167713006624999195275153878029703733324089715812834524648134235820796889753059981885697801028428400474787462865020685080272578108855793170774197267 : Int) * 5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 * 1452771167797 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogUp - q11EdgeEndpoint0082E2LogDown) / q11EdgeEndpoint0082E2LogDown)) = N3.frac (1465541503038691167713006624999195275153878029703733324089715812834524648134235820796889753059981885697801028428400474787462865020685080272578108855793170774197267) (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpoint0082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1465541503038691167713006624999195275153878029703733324089715812834524648134235820796889753059981885697801028428400474787462865020685080272578108855793170774197267 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840) * (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 : Int) = (-903400652003403972152463380470748567875872953518481398384583583147498445484275713390783925010069401967052234073552593821487020835041094174781044669828945509633101089601882543709 : Int) * 5260250747397085375943591858232307335774025953815564925336497704116579694051620095540178242409943678899064999572651888873946417628875156711302682987555639357603840 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogUp - q11EdgeEndpoint0082E2LogDown) / q11EdgeEndpoint0082E2LogDown)) + ((q11EdgeEndpoint0082E2LogK : Rat) * L2.lo)) = N3.frac (-903400652003403972152463380470748567875872953518481398384583583147498445484275713390783925010069401967052234073552593821487020835041094174781044669828945509633101089601882543709) (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1980038764317 : Int) * 501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 ≤ (-903400652017745589297505383504300975955507341283118907808256687284488998009276612270762226932297266957270343976970461547828226679720501826483537696743981755603382504488611490211 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-903400652017745589297505383504300975955507341283118907808256687284488998009276612270762226932297266957270343976970461547828226679720501826483537696743981755603382504488611490211 : Int) * 1099511627776 < ((-1980038764317 : Int)+1) * 501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogK : Rat) * L2.hi))) = N3.frac (-1980038764317) 1099511627776 := root129_rdn_cert (-1980038764317 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1980038764285 : Int)-1) * 501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 < (-903400652003403972152463380470748567875872953518481398384583583147498445484275713390783925010069401967052234073552593821487020835041094174781044669828945509633101089601882543709 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-903400652003403972152463380470748567875872953518481398384583583147498445484275713390783925010069401967052234073552593821487020835041094174781044669828945509633101089601882543709 : Int) * 1099511627776 ≤ (-1980038764285 : Int) * 501656603564938104242667375395994885995295138722950451406144876872690171628152856401460479966158264055162906605973423850435868990790858908777492808108867584000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogUp - q11EdgeEndpoint0082E2LogDown) / q11EdgeEndpoint0082E2LogDown)) + ((q11EdgeEndpoint0082E2LogK : Rat) * L2.lo))) = N3.frac (-1980038764285) 1099511627776 := root129_rup_cert (-1980038764285 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpoint0082E2LogPositive.lo = N3.frac (-1980038764317) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpoint0082E2LogPositive.hi = N3.frac (-1980038764285) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1980038764317 : Int) * 1099511627776 = (-1980038764317 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1980038764285 : Int) * 1099511627776 = (-1980038764285 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082E2LogY * q11EdgeEndpoint0082E2LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082E2LogY ^ 2))))) + ((q11EdgeEndpoint0082E2LogUp - q11EdgeEndpoint0082E2LogDown) / q11EdgeEndpoint0082E2LogDown)) + ((q11EdgeEndpoint0082E2LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpoint0082E2LogValue : QI := ⟨((-1980038764317 : Rat) / 1099511627776), ((-1980038764285 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082E2LogValue_exact : logI q11EdgeEndpoint0082E2LogArgument = q11EdgeEndpoint0082E2LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082E2LogArgument q11EdgeEndpoint0082E2LogK q11EdgeEndpoint0082E2LogPositive q11EdgeEndpoint0082E2LogValue q11EdgeEndpoint0082E2LogK_exact q11EdgeEndpoint0082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2LogArgument = N3.frac (64516) (390625) := by simp only [q11EdgeEndpoint0082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 390625 < (64516 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082E2LogPositive.lo = N3.frac (-1980038764317) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082E2LogPositive.hi = N3.frac (-1980038764285) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082E2LogValue.lo = N3.frac (-1980038764317) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082E2LogValue.hi = N3.frac (-1980038764285) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1980038764317 : Int) * 1099511627776 = (-1980038764317 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082E2LogPositive.lo = q11EdgeEndpoint0082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1980038764285 : Int) * 1099511627776 = (-1980038764285 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082E2LogPositive.hi = q11EdgeEndpoint0082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082E2AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082E2AtanArgument = q11EdgeEndpoint0082E2AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082E2AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082E2AtanArgument = q11EdgeEndpoint0082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082E2AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082E2AtanMagnitude = q11EdgeEndpoint0082E2AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082E2AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082E2AtanMagnitude = q11EdgeEndpoint0082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082E2AtanIndex_exact : atIdx q11EdgeEndpoint0082E2AtanReduced = q11EdgeEndpoint0082E2AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082E2AtanIndex]
theorem q11EdgeEndpoint0082E2AtanRatio_exact : (q11EdgeEndpoint0082E2AtanReduced - (q11EdgeEndpoint0082E2AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082E2AtanReduced * ((q11EdgeEndpoint0082E2AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082E2AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082E2AtanReduced - ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082E2AtanReduced * ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082E2AtanReduced * ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082E2AtanReduced - ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082E2AtanReduced * ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082E2AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082E2AtanReduced - ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082E2AtanReduced * ((q11EdgeEndpoint0082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082E2AtanDown_exact : rdn q11EdgeEndpoint0082E2AtanRatio = q11EdgeEndpoint0082E2AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082E2AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082E2AtanRatio) = q11EdgeEndpoint0082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082E2AtanUp_exact : rup q11EdgeEndpoint0082E2AtanRatio = q11EdgeEndpoint0082E2AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082E2AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082E2AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082E2AtanRatio) = q11EdgeEndpoint0082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082E2AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082E2AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082E2AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082E2AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082E2AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082E2AtanH6_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082E2AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082E2AtanH5_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082E2AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH6)) = q11EdgeEndpoint0082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E2AtanDown ^ 2) 5 0 q11EdgeEndpoint0082E2AtanH6 q11EdgeEndpoint0082E2AtanH5 q11EdgeEndpoint0082E2AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082E2AtanH4_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082E2AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH5)) = q11EdgeEndpoint0082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E2AtanDown ^ 2) 4 1 q11EdgeEndpoint0082E2AtanH5 q11EdgeEndpoint0082E2AtanH4 q11EdgeEndpoint0082E2AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082E2AtanH3_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082E2AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E2AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH4)) = q11EdgeEndpoint0082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E2AtanDown ^ 2) 3 2 q11EdgeEndpoint0082E2AtanH4 q11EdgeEndpoint0082E2AtanH3 q11EdgeEndpoint0082E2AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082E2AtanH2_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082E2AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E2AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH3)) = q11EdgeEndpoint0082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E2AtanDown ^ 2) 2 3 q11EdgeEndpoint0082E2AtanH3 q11EdgeEndpoint0082E2AtanH2 q11EdgeEndpoint0082E2AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082E2AtanH1_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082E2AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E2AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH2)) = q11EdgeEndpoint0082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E2AtanDown ^ 2) 1 4 q11EdgeEndpoint0082E2AtanH2 q11EdgeEndpoint0082E2AtanH1 q11EdgeEndpoint0082E2AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082E2AtanH0_exact : hsum (-q11EdgeEndpoint0082E2AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082E2AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082E2AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082E2AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082E2AtanDown ^ 2)) * q11EdgeEndpoint0082E2AtanH1)) = q11EdgeEndpoint0082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082E2AtanDown ^ 2) 0 5 q11EdgeEndpoint0082E2AtanH1 q11EdgeEndpoint0082E2AtanH0 q11EdgeEndpoint0082E2AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082E2AtanP0_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082E2AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082E2AtanP1_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082E2AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2AtanP0 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2AtanP0 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = q11EdgeEndpoint0082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2AtanDown ^ 2) 0 q11EdgeEndpoint0082E2AtanP0 q11EdgeEndpoint0082E2AtanP1 q11EdgeEndpoint0082E2AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082E2AtanP2_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082E2AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2AtanP1 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2AtanP1 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = q11EdgeEndpoint0082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2AtanDown ^ 2) 1 q11EdgeEndpoint0082E2AtanP1 q11EdgeEndpoint0082E2AtanP2 q11EdgeEndpoint0082E2AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082E2AtanP3_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082E2AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2AtanP2 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2AtanP2 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = q11EdgeEndpoint0082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2AtanDown ^ 2) 2 q11EdgeEndpoint0082E2AtanP2 q11EdgeEndpoint0082E2AtanP3 q11EdgeEndpoint0082E2AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082E2AtanP4_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082E2AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2AtanP3 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2AtanP3 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = q11EdgeEndpoint0082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2AtanDown ^ 2) 3 q11EdgeEndpoint0082E2AtanP3 q11EdgeEndpoint0082E2AtanP4 q11EdgeEndpoint0082E2AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082E2AtanP5_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082E2AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2AtanP4 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2AtanP4 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = q11EdgeEndpoint0082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2AtanDown ^ 2) 4 q11EdgeEndpoint0082E2AtanP4 q11EdgeEndpoint0082E2AtanP5 q11EdgeEndpoint0082E2AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082E2AtanP6_exact : (q11EdgeEndpoint0082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082E2AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082E2AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082E2AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanDown) := pow_two q11EdgeEndpoint0082E2AtanDown
  have hBridge10 : (q11EdgeEndpoint0082E2AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082E2AtanP5 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082E2AtanP5 * (q11EdgeEndpoint0082E2AtanDown ^ 2)) = q11EdgeEndpoint0082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082E2AtanDown ^ 2) 5 q11EdgeEndpoint0082E2AtanP5 q11EdgeEndpoint0082E2AtanP6 q11EdgeEndpoint0082E2AtanP5_exact hBridge19
def q11EdgeEndpoint0082E2AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082E2AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082E2AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082E2AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082E2AtanSeries_exact : atser q11EdgeEndpoint0082E2AtanRatio = q11EdgeEndpoint0082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082E2AtanRatio q11EdgeEndpoint0082E2AtanDown q11EdgeEndpoint0082E2AtanUp q11EdgeEndpoint0082E2AtanH0 q11EdgeEndpoint0082E2AtanP6 q11EdgeEndpoint0082E2AtanSeries
    q11EdgeEndpoint0082E2AtanDown_exact q11EdgeEndpoint0082E2AtanUp_exact q11EdgeEndpoint0082E2AtanH0_exact q11EdgeEndpoint0082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082E2AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082E2AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082E2AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanH0) - ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanH0) + ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082E2AtanUp - q11EdgeEndpoint0082E2AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanH0) + ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082E2AtanUp - q11EdgeEndpoint0082E2AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082E2AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082E2AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanH0) - ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanH0) + ((q11EdgeEndpoint0082E2AtanDown * q11EdgeEndpoint0082E2AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082E2AtanUp - q11EdgeEndpoint0082E2AtanDown)) = q11EdgeEndpoint0082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082E2AtanShifted_exact : atanS q11EdgeEndpoint0082E2AtanReduced = q11EdgeEndpoint0082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082E2AtanReduced q11EdgeEndpoint0082E2AtanRatio q11EdgeEndpoint0082E2AtanIndex q11EdgeEndpoint0082E2AtanSeries q11EdgeEndpoint0082E2AtanShifted
    q11EdgeEndpoint0082E2AtanIndex_exact q11EdgeEndpoint0082E2AtanRatio_exact q11EdgeEndpoint0082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082E2AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082E2AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082E2AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082E2AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082E2AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082E2AtanSeries.lo) = q11EdgeEndpoint0082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082E2AtanSeries.hi) = q11EdgeEndpoint0082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082E2AtanPositive_exact : atanP q11EdgeEndpoint0082E2AtanMagnitude = q11EdgeEndpoint0082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082E2AtanMagnitude q11EdgeEndpoint0082E2AtanReduced q11EdgeEndpoint0082E2AtanShifted q11EdgeEndpoint0082E2AtanPositive
    q11EdgeEndpoint0082E2AtanReduced_exact q11EdgeEndpoint0082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082E2AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082E2AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082E2AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082E2AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082E2AtanShifted.lo = q11EdgeEndpoint0082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082E2AtanShifted.hi = q11EdgeEndpoint0082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082E2AtanValue_exact : atanI q11EdgeEndpoint0082E2AtanArgument = q11EdgeEndpoint0082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082E2AtanArgument q11EdgeEndpoint0082E2AtanMagnitude q11EdgeEndpoint0082E2AtanPositive q11EdgeEndpoint0082E2AtanValue
    q11EdgeEndpoint0082E2AtanMagnitude_exact q11EdgeEndpoint0082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082E2AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082E2AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082E2AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082E2AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082E2AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082E2AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082E2AtanPositive.lo) = q11EdgeEndpoint0082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082E2AtanPositive.hi) = q11EdgeEndpoint0082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082E2 : EV := ⟨⟨((-424592701219 : Rat) / 549755813888), ((-424592701215 : Rat) / 549755813888)⟩, ⟨((-1980038764317 : Rat) / 2199023255552), ((-1980038764285 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082E2AtU_exact : edge q11EdgeEndpoint0082E2U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082E2 := by
  refine q11Edge082_exact q11EdgeEndpoint0082E2U q11EdgeEndpoint0082Y q11EdgeEndpoint0082E2LogArgument q11EdgeEndpoint0082E2AtanArgument q11EdgeEndpoint0082E2LogValue q11EdgeEndpoint0082E2AtanValue q11EdgeEndpoint0082E2
    q11EdgeEndpoint0082E2LogArgument_exact q11EdgeEndpoint0082E2AtanArgument_exact q11EdgeEndpoint0082E2LogValue_exact q11EdgeEndpoint0082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082E2U = N3.frac (254) (625) := by simp only [q11EdgeEndpoint0082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 625 ≤ (254 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082E2LogValue.lo = N3.frac (-1980038764317) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082E2LogValue.hi = N3.frac (-1980038764285) (1099511627776) := by simp only [q11EdgeEndpoint0082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1980038764317 : Int) * (2199023255552 : Int) = (-1980038764317 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) = N3.frac (-1980038764317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1980038764285 : Int) * (2199023255552 : Int) = (-1980038764285 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) = N3.frac (-1980038764285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082E2AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082E2AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1980038764317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4179062019869 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4179062019869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (254 : Int) * (-4179062019869 : Int) * (687194767360000 : Int) = (-530740876523363 : Int) * 625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) - (1 : Rat))) = N3.frac (-530740876523363) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-530740876523363 : Int) * 1 + (0 : Int) * 687194767360000) * (687194767360000 : Int) = (-530740876523363 : Int) * 687194767360000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.lo)) = N3.frac (-530740876523363) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1980038764285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4179062019837 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4179062019837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (254 : Int) * (-4179062019837 : Int) * (687194767360000 : Int) = (-530740876519299 : Int) * 625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) - (1 : Rat))) = N3.frac (-530740876519299) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-530740876519299 : Int) * 1 + (0 : Int) * 687194767360000) * (687194767360000 : Int) = (-530740876519299 : Int) * 687194767360000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.hi)) = N3.frac (-530740876519299) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687194767360000 : Nat) := by decide +kernel
  have hInt79 : (-849185402438 : Int) * 687194767360000 ≤ (-530740876523363 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-530740876523363 : Int) * 1099511627776 < ((-849185402438 : Int)+1) * 687194767360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.lo))) = N3.frac (-849185402438) 1099511627776 := root129_rdn_cert (-849185402438 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687194767360000 : Nat) := by decide +kernel
  have hInt83 : ((-849185402430 : Int)-1) * 687194767360000 < (-530740876519299 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-530740876519299 : Int) * 1099511627776 ≤ (-849185402430 : Int) * 687194767360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.hi))) = N3.frac (-849185402430) 1099511627776 := root129_rup_cert (-849185402430 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082E2.g.lo = N3.frac (-424592701219) (549755813888) := by simp only [q11EdgeEndpoint0082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-849185402438 : Int) * 549755813888 = (-424592701219 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.lo))) = q11EdgeEndpoint0082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082E2.g.hi = N3.frac (-424592701215) (549755813888) := by simp only [q11EdgeEndpoint0082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-849185402430 : Int) * 549755813888 = (-424592701215 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082E2AtanValue.hi))) = q11EdgeEndpoint0082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082E2.l.lo = N3.frac (-1980038764317) (2199023255552) := by simp only [q11EdgeEndpoint0082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1980038764317 : Int) * 2199023255552 = (-1980038764317 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.lo) = q11EdgeEndpoint0082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082E2.l.hi = N3.frac (-1980038764285) (2199023255552) := by simp only [q11EdgeEndpoint0082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1980038764285 : Int) * 2199023255552 = (-1980038764285 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082E2LogValue.hi) = q11EdgeEndpoint0082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082E2.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082E2AtanValue.lo = q11EdgeEndpoint0082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082E2.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082E2AtanValue.hi = q11EdgeEndpoint0082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082E2_exact : edge (q11EdgeEndpoint0082X - 2) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082E2 := by
  rw [q11EdgeEndpoint0082E2U_exact]
  exact q11EdgeEndpoint0082E2AtU_exact

end Li2Lean.P0.Q11Data
end
