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

def q11EdgeEndpoint0082F01U : Rat := ((4883 : Rat) / 1250)
def q11EdgeEndpoint0082F01LogArgument : Rat := ((23843689 : Rat) / 1562500)
def q11EdgeEndpoint0082F01AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F01U_exact : q11EdgeEndpoint0082X + frequencyEdge 1 = q11EdgeEndpoint0082F01U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 2 + (3 : Int) * 625) * (1250 : Int) = (4883 : Int) * 625 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X + frequencyEdge 1) = N3.frac (4883) (1250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082F01U = N3.frac (4883) (1250) := by simp only [q11EdgeEndpoint0082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4883 : Int) * 1250 = (4883 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X + frequencyEdge 1) = q11EdgeEndpoint0082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082F01LogArgument_exact : q11EdgeEndpoint0082F01U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082F01LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082F01U = N3.frac (4883) (1250) := by simp only [q11EdgeEndpoint0082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4883 : Int) * (4883 : Int) * (1562500 : Int) = (23843689 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01U * q11EdgeEndpoint0082F01U) = N3.frac (23843689) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01U ^ 2) = (q11EdgeEndpoint0082F01U * q11EdgeEndpoint0082F01U) := pow_two q11EdgeEndpoint0082F01U
  have hBridge8 : (q11EdgeEndpoint0082F01U ^ 2) = N3.frac (23843689) (1562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((23843689 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (23843689 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082F01U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (23843689) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082F01LogArgument = N3.frac (23843689) (1562500) := by simp only [q11EdgeEndpoint0082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23843689 : Int) * 1562500 = (23843689 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082F01U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082F01AtanArgument_exact : q11EdgeEndpoint0082F01U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F01AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082F01U = N3.frac (4883) (1250) := by simp only [q11EdgeEndpoint0082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082F01U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082F01U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082F01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082F01U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082F01AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082F01LogK : Int := 4
def q11EdgeEndpoint0082F01LogDown : Rat := ((524328266091 : Rat) / 549755813888)
def q11EdgeEndpoint0082F01LogUp : Rat := ((1048656532183 : Rat) / 1099511627776)
def q11EdgeEndpoint0082F01LogY : Rat := ((-25427547797 : Rat) / 1074084079979)
theorem q11EdgeEndpoint0082F01LogK_exact : logRed q11EdgeEndpoint0082F01LogArgument = q11EdgeEndpoint0082F01LogK := by
  have hBridge1 : q11EdgeEndpoint0082F01LogArgument = N3.frac (23843689) (1562500) := by simp only [q11EdgeEndpoint0082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (8709 : Int) * 23843689 + (-132899 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082F01LogArgument.num = (23843689 : Int) ∧ q11EdgeEndpoint0082F01LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (8709) (-132899) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 24 ≤ 23843689 := by decide +kernel
  have hInt6 : (23843689 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 23843689 = 24 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 20 ≤ 1562500 := by decide +kernel
  have hInt9 : (1562500 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1562500 = 20 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23843689 : Int) * 1 * (25000000 : Int) = (23843689 : Int) * 1562500 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F01LogArgument / pow2z (4 : Int)) = N3.frac (23843689) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (23843689 : Int) * 3 ≤ (4 : Int) * 25000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (25000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 25000000 ≤ (23843689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (24 : Int) - 20 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23843689 : Int) - (Nat.log2 1562500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082F01LogDown_exact : rdn (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK) = q11EdgeEndpoint0082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeEndpoint0082F01LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogArgument = N3.frac (23843689) (1562500) := by simp only [q11EdgeEndpoint0082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23843689 : Int) * 1 * (25000000 : Int) = (23843689 : Int) * 1562500 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK) = N3.frac (23843689) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : (1048656532182 : Int) * 25000000 ≤ (23843689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23843689 : Int) * 1099511627776 < ((1048656532182 : Int)+1) * 25000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK)) = N3.frac (1048656532182) 1099511627776 := root129_rdn_cert (1048656532182 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F01LogDown = N3.frac (524328266091) (549755813888) := by simp only [q11EdgeEndpoint0082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1048656532182 : Int) * 549755813888 = (524328266091 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK)) = q11EdgeEndpoint0082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F01LogUp_exact : rup (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK) = q11EdgeEndpoint0082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeEndpoint0082F01LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogArgument = N3.frac (23843689) (1562500) := by simp only [q11EdgeEndpoint0082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23843689 : Int) * 1 * (25000000 : Int) = (23843689 : Int) * 1562500 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK) = N3.frac (23843689) (25000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000000 : Nat) := by decide +kernel
  have hInt17 : ((1048656532183 : Int)-1) * 25000000 < (23843689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23843689 : Int) * 1099511627776 ≤ (1048656532183 : Int) * 25000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK)) = N3.frac (1048656532183) 1099511627776 := root129_rup_cert (1048656532183 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F01LogUp = N3.frac (1048656532183) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1048656532183 : Int) * 1099511627776 = (1048656532183 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082F01LogArgument / pow2z q11EdgeEndpoint0082F01LogK)) = q11EdgeEndpoint0082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F01LogY_exact : logCoordinate q11EdgeEndpoint0082F01LogDown = q11EdgeEndpoint0082F01LogY := by
  have hBridge1 : q11EdgeEndpoint0082F01LogDown = N3.frac (524328266091) (549755813888) := by simp only [q11EdgeEndpoint0082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((524328266091 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25427547797 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082F01LogDown - (1 : Rat)) = N3.frac (-25427547797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((524328266091 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1074084079979 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082F01LogDown + (1 : Rat)) = N3.frac (1074084079979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-25427547797 : Int) * 549755813888 * (1074084079979 : Int) = (-25427547797 : Int) * 549755813888 * (1074084079979 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082F01LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F01LogDown + (1 : Rat))) = N3.frac (-25427547797) (1074084079979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082F01LogDown = ((q11EdgeEndpoint0082F01LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082F01LogDown = N3.frac (-25427547797) (1074084079979) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-25427547797 : Int) * 1074084079979 = (-25427547797 : Int) * 1074084079979 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082F01LogDown = q11EdgeEndpoint0082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082F01LogH0 : Rat := ((7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028 : Rat) / 7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465)
def q11EdgeEndpoint0082F01LogH1 : Rat := ((2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907 : Rat) / 6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865)
def q11EdgeEndpoint0082F01LogH2 : Rat := ((1064478290012083187202785944227760343458048375935032168934340037935370040928 : Rat) / 5320260728820810223152729739950608602666330493082388406537992906378036409265)
def q11EdgeEndpoint0082F01LogH3 : Rat := ((131818895289251499161891759972339777316309737065535 : Rat) / 922330038023151475180012503776851920370992287415333)
def q11EdgeEndpoint0082F01LogH4 : Rat := ((12696041761190402031023732 : Rat) / 114212004475569151995403659)
def q11EdgeEndpoint0082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F01LogP1 : Rat := ((646560186968719553209 : Rat) / 1153656610864334868640441)
def q11EdgeEndpoint0082F01LogP2 : Rat := ((418040075373025585947713446517444582197681 : Rat) / 1330923575790983369668127711077708398803740674481)
def q11EdgeEndpoint0082F01LogP3 : Rat := ((270288069293601037271926621884814420055965348819621213635908329 : Rat) / 1535428781766467596869474672424418067147570127873705167832032584813286121)
def q11EdgeEndpoint0082F01LogP4 : Rat := ((174757504617884912992150238292956995397757192800864373821707923083184648867761777761 : Rat) / 1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361)
def q11EdgeEndpoint0082F01LogP5 : Rat := ((112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049 : Rat) / 2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201)
def q11EdgeEndpoint0082F01LogP6 : Rat := ((73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241 : Rat) / 2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641)
theorem q11EdgeEndpoint0082F01LogH6_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 6 0 = q11EdgeEndpoint0082F01LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082F01LogH5_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 5 1 = q11EdgeEndpoint0082F01LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (646560186968719553209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153656610864334868640441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH6)) = q11EdgeEndpoint0082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 5 0 q11EdgeEndpoint0082F01LogH6 q11EdgeEndpoint0082F01LogH5 q11EdgeEndpoint0082F01LogH6_exact hBridge32
theorem q11EdgeEndpoint0082F01LogH4_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 4 2 = q11EdgeEndpoint0082F01LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH4 = N3.frac (12696041761190402031023732) (114212004475569151995403659) := by simp only [q11EdgeEndpoint0082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12690222719507683555044851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (646560186968719553209 : Int) * (1 : Int) * (12690222719507683555044851 : Int) = (646560186968719553209 : Int) * 1153656610864334868640441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH5) = N3.frac (646560186968719553209) (12690222719507683555044851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12690222719507683555044851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (114212004475569151995403659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12690222719507683555044851 + (646560186968719553209 : Int) * 9) * (114212004475569151995403659 : Int) = (12696041761190402031023732 : Int) * 9 * 12690222719507683555044851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH5)) = N3.frac (12696041761190402031023732) (114212004475569151995403659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114212004475569151995403659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114212004475569151995403659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12696041761190402031023732 : Int) * 114212004475569151995403659 = (12696041761190402031023732 : Int) * 114212004475569151995403659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH5)) = q11EdgeEndpoint0082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 4 1 q11EdgeEndpoint0082F01LogH5 q11EdgeEndpoint0082F01LogH4 q11EdgeEndpoint0082F01LogH5_exact hBridge32
theorem q11EdgeEndpoint0082F01LogH3_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 3 3 = q11EdgeEndpoint0082F01LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH3 = N3.frac (131818895289251499161891759972339777316309737065535) (922330038023151475180012503776851920370992287415333) := by simp only [q11EdgeEndpoint0082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F01LogH4 = N3.frac (12696041761190402031023732) (114212004475569151995403659) := by simp only [q11EdgeEndpoint0082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114212004475569151995403659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (131761434003307353597144643396693131481570326773619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (646560186968719553209 : Int) * (12696041761190402031023732 : Int) * (131761434003307353597144643396693131481570326773619 : Int) = (8208755134877937821016653663806547819915755988 : Int) * 1153656610864334868640441 * 114212004475569151995403659 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH4) = N3.frac (8208755134877937821016653663806547819915755988) (131761434003307353597144643396693131481570326773619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (131761434003307353597144643396693131481570326773619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (922330038023151475180012503776851920370992287415333 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 131761434003307353597144643396693131481570326773619 + (8208755134877937821016653663806547819915755988 : Int) * 7) * (922330038023151475180012503776851920370992287415333 : Int) = (131818895289251499161891759972339777316309737065535 : Int) * 7 * 131761434003307353597144643396693131481570326773619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH4)) = N3.frac (131818895289251499161891759972339777316309737065535) (922330038023151475180012503776851920370992287415333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (922330038023151475180012503776851920370992287415333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (922330038023151475180012503776851920370992287415333 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131818895289251499161891759972339777316309737065535 : Int) * 922330038023151475180012503776851920370992287415333 = (131818895289251499161891759972339777316309737065535 : Int) * 922330038023151475180012503776851920370992287415333 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH4)) = q11EdgeEndpoint0082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 3 2 q11EdgeEndpoint0082F01LogH4 q11EdgeEndpoint0082F01LogH3 q11EdgeEndpoint0082F01LogH4_exact hBridge32
theorem q11EdgeEndpoint0082F01LogH2_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 2 4 = q11EdgeEndpoint0082F01LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH2 = N3.frac (1064478290012083187202785944227760343458048375935032168934340037935370040928) (5320260728820810223152729739950608602666330493082388406537992906378036409265) := by simp only [q11EdgeEndpoint0082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F01LogH3 = N3.frac (131818895289251499161891759972339777316309737065535) (922330038023151475180012503776851920370992287415333) := by simp only [q11EdgeEndpoint0082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (922330038023151475180012503776851920370992287415333 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1064052145764162044630545947990121720533266098616477681307598581275607281853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (646560186968719553209 : Int) * (131818895289251499161891759972339777316309737065535 : Int) * (1064052145764162044630545947990121720533266098616477681307598581275607281853 : Int) = (85228849584228514447999247527724584956455463710897525348291331952551815 : Int) * 1153656610864334868640441 * 922330038023151475180012503776851920370992287415333 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH3) = N3.frac (85228849584228514447999247527724584956455463710897525348291331952551815) (1064052145764162044630545947990121720533266098616477681307598581275607281853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1064052145764162044630545947990121720533266098616477681307598581275607281853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5320260728820810223152729739950608602666330493082388406537992906378036409265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1064052145764162044630545947990121720533266098616477681307598581275607281853 + (85228849584228514447999247527724584956455463710897525348291331952551815 : Int) * 5) * (5320260728820810223152729739950608602666330493082388406537992906378036409265 : Int) = (1064478290012083187202785944227760343458048375935032168934340037935370040928 : Int) * 5 * 1064052145764162044630545947990121720533266098616477681307598581275607281853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH3)) = N3.frac (1064478290012083187202785944227760343458048375935032168934340037935370040928) (5320260728820810223152729739950608602666330493082388406537992906378036409265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5320260728820810223152729739950608602666330493082388406537992906378036409265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5320260728820810223152729739950608602666330493082388406537992906378036409265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1064478290012083187202785944227760343458048375935032168934340037935370040928 : Int) * 5320260728820810223152729739950608602666330493082388406537992906378036409265 = (1064478290012083187202785944227760343458048375935032168934340037935370040928 : Int) * 5320260728820810223152729739950608602666330493082388406537992906378036409265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH3)) = q11EdgeEndpoint0082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 2 3 q11EdgeEndpoint0082F01LogH3 q11EdgeEndpoint0082F01LogH2 q11EdgeEndpoint0082F01LogH3_exact hBridge32
theorem q11EdgeEndpoint0082F01LogH1_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 1 5 = q11EdgeEndpoint0082F01LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH1 = N3.frac (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907) (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865) := by simp only [q11EdgeEndpoint0082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F01LogH2 = N3.frac (1064478290012083187202785944227760343458048375935032168934340037935370040928) (5320260728820810223152729739950608602666330493082388406537992906378036409265) := by simp only [q11EdgeEndpoint0082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5320260728820810223152729739950608602666330493082388406537992906378036409265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (646560186968719553209 : Int) * (1064478290012083187202785944227760343458048375935032168934340037935370040928 : Int) * (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) = (688249282214355381266491652136509860402040833590961331833062747015856000847267069473856203737952 : Int) * 1153656610864334868640441 * 5320260728820810223152729739950608602666330493082388406537992906378036409265 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH2) = N3.frac (688249282214355381266491652136509860402040833590961331833062747015856000847267069473856203737952) (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 + (688249282214355381266491652136509860402040833590961331833062747015856000847267069473856203737952 : Int) * 3) * (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) = (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907 : Int) * 3 * 6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH2)) = N3.frac (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907) (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907 : Int) * 6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 = (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907 : Int) * 6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH2)) = q11EdgeEndpoint0082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 1 4 q11EdgeEndpoint0082F01LogH2 q11EdgeEndpoint0082F01LogH1 q11EdgeEndpoint0082F01LogH2_exact hBridge32
theorem q11EdgeEndpoint0082F01LogH0_exact : hsum (q11EdgeEndpoint0082F01LogY ^ 2) 0 6 = q11EdgeEndpoint0082F01LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge8 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F01LogH0 = N3.frac (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028) (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465) := by simp only [q11EdgeEndpoint0082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F01LogH1 = N3.frac (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907) (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865) := by simp only [q11EdgeEndpoint0082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (646560186968719553209 : Int) * (2046606236390891714605917693434167980438707640259601494222796794875701593187523155237778445539099907 : Int) * (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) = (1323254110852242394612798719017631155678670212351107747472225281390933974806208172172871815069833990062870103049053451563 : Int) * 1153656610864334868640441 * 6137753961326032077673953605346094411734916798278031598672891196386057211560027664504913768006085865 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH1) = N3.frac (1323254110852242394612798719017631155678670212351107747472225281390933974806208172172871815069833990062870103049053451563) (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 + (1323254110852242394612798719017631155678670212351107747472225281390933974806208172172871815069833990062870103049053451563 : Int) * 1) * (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) = (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028 : Int) * 1 * 7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH1)) = N3.frac (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028) (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028 : Int) * 7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 = (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028 : Int) * 7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F01LogY ^ 2) * q11EdgeEndpoint0082F01LogH1)) = q11EdgeEndpoint0082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 0 5 q11EdgeEndpoint0082F01LogH1 q11EdgeEndpoint0082F01LogH0 q11EdgeEndpoint0082F01LogH1_exact hBridge32
theorem q11EdgeEndpoint0082F01LogP0_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F01LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F01LogP1_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F01LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP1 = N3.frac (646560186968719553209) (1153656610864334868640441) := by simp only [q11EdgeEndpoint0082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge10 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (646560186968719553209 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1 * 1153656610864334868640441 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogP0 * (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (646560186968719553209 : Int) * 1153656610864334868640441 = (646560186968719553209 : Int) * 1153656610864334868640441 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01LogP0 * (q11EdgeEndpoint0082F01LogY ^ 2)) = q11EdgeEndpoint0082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 0 q11EdgeEndpoint0082F01LogP0 q11EdgeEndpoint0082F01LogP1 q11EdgeEndpoint0082F01LogP0_exact hBridge19
theorem q11EdgeEndpoint0082F01LogP2_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F01LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP2 = N3.frac (418040075373025585947713446517444582197681) (1330923575790983369668127711077708398803740674481) := by simp only [q11EdgeEndpoint0082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01LogP1 = N3.frac (646560186968719553209) (1153656610864334868640441) := by simp only [q11EdgeEndpoint0082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge10 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge9.trans hBridge8
  have hInt11 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1330923575790983369668127711077708398803740674481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (646560186968719553209 : Int) * (646560186968719553209 : Int) * (1330923575790983369668127711077708398803740674481 : Int) = (418040075373025585947713446517444582197681 : Int) * 1153656610864334868640441 * 1153656610864334868640441 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogP1 * (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (418040075373025585947713446517444582197681) (1330923575790983369668127711077708398803740674481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330923575790983369668127711077708398803740674481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1330923575790983369668127711077708398803740674481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (418040075373025585947713446517444582197681 : Int) * 1330923575790983369668127711077708398803740674481 = (418040075373025585947713446517444582197681 : Int) * 1330923575790983369668127711077708398803740674481 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01LogP1 * (q11EdgeEndpoint0082F01LogY ^ 2)) = q11EdgeEndpoint0082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 1 q11EdgeEndpoint0082F01LogP1 q11EdgeEndpoint0082F01LogP2 q11EdgeEndpoint0082F01LogP1_exact hBridge19
theorem q11EdgeEndpoint0082F01LogP3_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F01LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP3 = N3.frac (270288069293601037271926621884814420055965348819621213635908329) (1535428781766467596869474672424418067147570127873705167832032584813286121) := by simp only [q11EdgeEndpoint0082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01LogP2 = N3.frac (418040075373025585947713446517444582197681) (1330923575790983369668127711077708398803740674481) := by simp only [q11EdgeEndpoint0082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge10 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge9.trans hBridge8
  have hInt11 : (1330923575790983369668127711077708398803740674481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1535428781766467596869474672424418067147570127873705167832032584813286121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (418040075373025585947713446517444582197681 : Int) * (646560186968719553209 : Int) * (1535428781766467596869474672424418067147570127873705167832032584813286121 : Int) = (270288069293601037271926621884814420055965348819621213635908329 : Int) * 1330923575790983369668127711077708398803740674481 * 1153656610864334868640441 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogP2 * (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (270288069293601037271926621884814420055965348819621213635908329) (1535428781766467596869474672424418067147570127873705167832032584813286121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535428781766467596869474672424418067147570127873705167832032584813286121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1535428781766467596869474672424418067147570127873705167832032584813286121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (270288069293601037271926621884814420055965348819621213635908329 : Int) * 1535428781766467596869474672424418067147570127873705167832032584813286121 = (270288069293601037271926621884814420055965348819621213635908329 : Int) * 1535428781766467596869474672424418067147570127873705167832032584813286121 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01LogP2 * (q11EdgeEndpoint0082F01LogY ^ 2)) = q11EdgeEndpoint0082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 2 q11EdgeEndpoint0082F01LogP2 q11EdgeEndpoint0082F01LogP3 q11EdgeEndpoint0082F01LogP2_exact hBridge19
theorem q11EdgeEndpoint0082F01LogP4_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F01LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP4 = N3.frac (174757504617884912992150238292956995397757192800864373821707923083184648867761777761) (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361) := by simp only [q11EdgeEndpoint0082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01LogP3 = N3.frac (270288069293601037271926621884814420055965348819621213635908329) (1535428781766467596869474672424418067147570127873705167832032584813286121) := by simp only [q11EdgeEndpoint0082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge10 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge9.trans hBridge8
  have hInt11 : (1535428781766467596869474672424418067147570127873705167832032584813286121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (270288069293601037271926621884814420055965348819621213635908329 : Int) * (646560186968719553209 : Int) * (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 : Int) = (174757504617884912992150238292956995397757192800864373821707923083184648867761777761 : Int) * 1535428781766467596869474672424418067147570127873705167832032584813286121 * 1153656610864334868640441 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogP3 * (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (174757504617884912992150238292956995397757192800864373821707923083184648867761777761) (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (174757504617884912992150238292956995397757192800864373821707923083184648867761777761 : Int) * 1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 = (174757504617884912992150238292956995397757192800864373821707923083184648867761777761 : Int) * 1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01LogP3 * (q11EdgeEndpoint0082F01LogY ^ 2)) = q11EdgeEndpoint0082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 3 q11EdgeEndpoint0082F01LogP3 q11EdgeEndpoint0082F01LogP4 q11EdgeEndpoint0082F01LogP3_exact hBridge19
theorem q11EdgeEndpoint0082F01LogP5_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F01LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP5 = N3.frac (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049) (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201) := by simp only [q11EdgeEndpoint0082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01LogP4 = N3.frac (174757504617884912992150238292956995397757192800864373821707923083184648867761777761) (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361) := by simp only [q11EdgeEndpoint0082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge10 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge9.trans hBridge8
  have hInt11 : (1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174757504617884912992150238292956995397757192800864373821707923083184648867761777761 : Int) * (646560186968719553209 : Int) * (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 : Int) = (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049 : Int) * 1771357564596257453874156884659767506994203982187022106399102798379814491070715054691172804619361 * 1153656610864334868640441 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogP4 * (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049) (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049 : Int) * 2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 = (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049 : Int) * 2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01LogP4 * (q11EdgeEndpoint0082F01LogY ^ 2)) = q11EdgeEndpoint0082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 4 q11EdgeEndpoint0082F01LogP4 q11EdgeEndpoint0082F01LogP5 q11EdgeEndpoint0082F01LogP4_exact hBridge19
theorem q11EdgeEndpoint0082F01LogP6_exact : (q11EdgeEndpoint0082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F01LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082F01LogP6 = N3.frac (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241) (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641) := by simp only [q11EdgeEndpoint0082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01LogP5 = N3.frac (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049) (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201) := by simp only [q11EdgeEndpoint0082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge10 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge9.trans hBridge8
  have hInt11 : (2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (112991244859926540064155701794976215597731217993331147549656413103908015118722715224868560622483472385049 : Int) * (646560186968719553209 : Int) * (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 : Int) = (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241 : Int) * 2043538364601020500834248867880675585037394938175290846919017337623759375597911767572243462639291798813544582342576178201 * 1153656610864334868640441 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01LogP5 * (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241) (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241 : Int) * 2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 = (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241 : Int) * 2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01LogP5 * (q11EdgeEndpoint0082F01LogY ^ 2)) = q11EdgeEndpoint0082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01LogY ^ 2) 5 q11EdgeEndpoint0082F01LogP5 q11EdgeEndpoint0082F01LogP6 q11EdgeEndpoint0082F01LogP5_exact hBridge19
def q11EdgeEndpoint0082F01LogPositive : QI := ⟨((2996424786441 : Rat) / 1099511627776), ((2996424786443 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082F01LogPositive_exact : logPos q11EdgeEndpoint0082F01LogArgument q11EdgeEndpoint0082F01LogK = q11EdgeEndpoint0082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082F01LogArgument q11EdgeEndpoint0082F01LogK q11EdgeEndpoint0082F01LogDown q11EdgeEndpoint0082F01LogUp q11EdgeEndpoint0082F01LogY q11EdgeEndpoint0082F01LogH0 q11EdgeEndpoint0082F01LogP6 q11EdgeEndpoint0082F01LogPositive
    q11EdgeEndpoint0082F01LogDown_exact q11EdgeEndpoint0082F01LogUp_exact q11EdgeEndpoint0082F01LogY_exact q11EdgeEndpoint0082F01LogH0_exact q11EdgeEndpoint0082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01LogDown = N3.frac (524328266091) (549755813888) := by simp only [q11EdgeEndpoint0082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F01LogUp = N3.frac (1048656532183) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F01LogY = N3.frac (-25427547797) (1074084079979) := by simp only [q11EdgeEndpoint0082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F01LogH0 = N3.frac (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028) (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465) := by simp only [q11EdgeEndpoint0082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082F01LogP6 = N3.frac (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241) (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641) := by simp only [q11EdgeEndpoint0082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (524328266091 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1074084079979 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-25427547797 : Int) * 1 < (0 : Int) * 1074084079979 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082F01LogY) = N3.frac (25427547797) (1074084079979) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25427547797) (1074084079979))
  have hInt18 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-25427547797 : Int) * (7082183687453388277785285125925558533310252130989733892321867300147717170421570482809996469860215916878994847920075510918028 : Int) * (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) = (-180082564219854739642984850842745303469667652690862563463325132082797423511332078091455552106771910135180820560804466089717352318984316 : Int) * 1074084079979 * 7080860433342536035390672327206540902154573460777382784574395074866326236446764274637823598045146082888931977817026457466465 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0) = N3.frac (-180082564219854739642984850842745303469667652690862563463325132082797423511332078091455552106771910135180820560804466089717352318984316) (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-180082564219854739642984850842745303469667652690862563463325132082797423511332078091455552106771910135180820560804466089717352318984316 : Int) * (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) = (-360165128439709479285969701685490606939335305381725126926650264165594847022664156182911104213543820270361641121608932179434704637968632 : Int) * 1 * 7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) = N3.frac (-360165128439709479285969701685490606939335305381725126926650264165594847022664156182911104213543820270361641121608932179434704637968632) (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2532197840167247120858854291784859331473362208563500513693375997610970554314046763916645264840513268816032798087103386550194577838364413774905443875139520539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25427547797 : Int) * (73055640402462475927453718165030505461084396378390575887870425488442019225531476135859134165019203699166265347945556891572241 : Int) * (2532197840167247120858854291784859331473362208563500513693375997610970554314046763916645264840513268816032798087103386550194577838364413774905443875139520539 : Int) = (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * 1074084079979 * 2357541543876858777462066401832864635617588118344952905529164912887530199204409489152783890170610973499966248946360584525252576235367642611226641 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) = N3.frac (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077) (2532197840167247120858854291784859331473362208563500513693375997610970554314046763916645264840513268816032798087103386550194577838364413774905443875139520539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1074084079979 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-25427547797 : Int) * (-25427547797 : Int) * (1153656610864334868640441 : Int) = (646560186968719553209 : Int) * 1074084079979 * 1074084079979 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) = N3.frac (646560186968719553209) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082F01LogY ^ 2) = (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogY) := pow_two q11EdgeEndpoint0082F01LogY
  have hBridge39 : (q11EdgeEndpoint0082F01LogY ^ 2) = N3.frac (646560186968719553209) (1153656610864334868640441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1153656610864334868640441 - (646560186968719553209 : Int) * 1) * (1153656610864334868640441 : Int) = (1153010050677366149087232 : Int) * 1 * 1153656610864334868640441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2)) = N3.frac (1153010050677366149087232) (1153656610864334868640441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2532197840167247120858854291784859331473362208563500513693375997610970554314046763916645264840513268816032798087103386550194577838364413774905443875139520539 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1153656610864334868640441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2530778684507268110805779850744409859505304929659873385946056945295830295982103650918509788672760997928350351358551882064149876650685914748316253337816137728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1153010050677366149087232 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * 1153656610864334868640441 * (2530778684507268110805779850744409859505304929659873385946056945295830295982103650918509788672760997928350351358551882064149876650685914748316253337816137728 : Int) = (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * 2532197840167247120858854291784859331473362208563500513693375997610970554314046763916645264840513268816032798087103386550194577838364413774905443875139520539 * (1153010050677366149087232 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))) = N3.frac (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077) (2530778684507268110805779850744409859505304929659873385946056945295830295982103650918509788672760997928350351358551882064149876650685914748316253337816137728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2530778684507268110805779850744409859505304929659873385946056945295830295982103650918509788672760997928350351358551882064149876650685914748316253337816137728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * (1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 : Int) = (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * 1 * 2530778684507268110805779850744409859505304929659873385946056945295830295982103650918509788672760997928350351358551882064149876650685914748316253337816137728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2)))) = N3.frac (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077) (1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeEndpoint0082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeEndpoint0082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1048656532183 : Int) * 549755813888 - (524328266091 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082F01LogUp - q11EdgeEndpoint0082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1048656532182 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (524328266091 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1048656532182 : Int) = (1 : Int) * 1099511627776 * (524328266091 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F01LogUp - q11EdgeEndpoint0082F01LogDown) / q11EdgeEndpoint0082F01LogDown) = N3.frac (1) (1048656532182) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-360165128439709479285969701685490606939335305381725126926650264165594847022664156182911104213543820270361641121608932179434704637968632 : Int) * 1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 - (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * 7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235) * (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) = (-9887476499868797971347084521373908123273728021665561935568021537039457978207410227355489186967756641373567294220306078442982223997063094801141771758175143577 : Int) * 7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 * 1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) = N3.frac (-9887476499868797971347084521373908123273728021665561935568021537039457978207410227355489186967756641373567294220306078442982223997063094801141771758175143577) (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-9887476499868797971347084521373908123273728021665561935568021537039457978207410227355489186967756641373567294220306078442982223997063094801141771758175143577 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560) * (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 : Int) = (54263994191167819907397263882743772820840395924143166464806277609779698164605472023187313431512730057742572838141111653478339153199049761815568234251178780719144791733081783 : Int) * 208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogK : Rat) * L2.lo)) = N3.frac (54263994191167819907397263882743772820840395924143166464806277609779698164605472023187313431512730057742572838141111653478339153199049761815568234251178780719144791733081783) (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-360165128439709479285969701685490606939335305381725126926650264165594847022664156182911104213543820270361641121608932179434704637968632 : Int) * 1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 + (1857625788174058923144291323146680311574793012362420066323180956650086514920394532172522999640061487483429421184870483614235904505903077 : Int) * 7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235) * (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) = (-9887476499868797970734068011276468678636111885027157432748339842959859356320760511660960637044026445756634704339085787573450515006055835208443923271227128167 : Int) * 7605439464006421073339244470405892336001727694466245230301102287068266842081592423935852042741216233346414177835513699369369634770404235 * 1265389342253634055402889925372204929752652464829936692973028472647915147991051825459254894336380498964175175679275941032074938325342957374158126668908068864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) = N3.frac (-9887476499868797970734068011276468678636111885027157432748339842959859356320760511660960637044026445756634704339085787573450515006055835208443923271227128167) (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1048656532182 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9887476499868797970734068011276468678636111885027157432748339842959859356320760511660960637044026445756634704339085787573450515006055835208443923271227128167 : Int) * 1048656532182 + (1 : Int) * 208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560) * (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) = (-9887476499669696324900222082779723398552350224508608319774747441039498380743105594747335426990505061372827814199735518421912171959037665879838357355646794087 : Int) * 208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 * 1048656532182 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogUp - q11EdgeEndpoint0082F01LogDown) / q11EdgeEndpoint0082F01LogDown)) = N3.frac (-9887476499669696324900222082779723398552350224508608319774747441039498380743105594747335426990505061372827814199735518421912171959037665879838357355646794087) (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-9887476499669696324900222082779723398552350224508608319774747441039498380743105594747335426990505061372827814199735518421912171959037665879838357355646794087 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560) * (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 : Int) = (54263994191186807720133967698631374978555934439987760358756742308837059558994291090623129028822924624927388026575958692637868426040154989286202015083207618052532582756477257 : Int) * 208789241471849619141476837686413813409187656696939554340549697986905999418523551200777057565502782329088903987080530270292364823681587966736090900369831362560 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogUp - q11EdgeEndpoint0082F01LogDown) / q11EdgeEndpoint0082F01LogDown)) + ((q11EdgeEndpoint0082F01LogK : Rat) * L2.hi)) = N3.frac (54263994191186807720133967698631374978555934439987760358756742308837059558994291090623129028822924624927388026575958692637868426040154989286202015083207618052532582756477257) (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2996424786441 : Int) * 19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 ≤ (54263994191167819907397263882743772820840395924143166464806277609779698164605472023187313431512730057742572838141111653478339153199049761815568234251178780719144791733081783 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (54263994191167819907397263882743772820840395924143166464806277609779698164605472023187313431512730057742572838141111653478339153199049761815568234251178780719144791733081783 : Int) * 1099511627776 < ((2996424786441 : Int)+1) * 19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogK : Rat) * L2.lo))) = N3.frac (2996424786441) 1099511627776 := root129_rdn_cert (2996424786441 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2996424786443 : Int)-1) * 19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 < (54263994191186807720133967698631374978555934439987760358756742308837059558994291090623129028822924624927388026575958692637868426040154989286202015083207618052532582756477257 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (54263994191186807720133967698631374978555934439987760358756742308837059558994291090623129028822924624927388026575958692637868426040154989286202015083207618052532582756477257 : Int) * 1099511627776 ≤ (2996424786443 : Int) * 19911693713364564813754733818665868130606427831357913431220025824251747075893740768506723171758917076977625273426106478718983156555327221559151735341056000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogUp - q11EdgeEndpoint0082F01LogDown) / q11EdgeEndpoint0082F01LogDown)) + ((q11EdgeEndpoint0082F01LogK : Rat) * L2.hi))) = N3.frac (2996424786443) 1099511627776 := root129_rup_cert (2996424786443 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082F01LogPositive.lo = N3.frac (2996424786441) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082F01LogPositive.hi = N3.frac (2996424786443) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2996424786441 : Int) * 1099511627776 = (2996424786441 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2996424786443 : Int) * 1099511627776 = (2996424786443 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F01LogY * q11EdgeEndpoint0082F01LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F01LogY) * q11EdgeEndpoint0082F01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F01LogY ^ 2))))) + ((q11EdgeEndpoint0082F01LogUp - q11EdgeEndpoint0082F01LogDown) / q11EdgeEndpoint0082F01LogDown)) + ((q11EdgeEndpoint0082F01LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082F01LogValue : QI := ⟨((2996424786441 : Rat) / 1099511627776), ((2996424786443 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082F01LogValue_exact : logI q11EdgeEndpoint0082F01LogArgument = q11EdgeEndpoint0082F01LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082F01LogArgument q11EdgeEndpoint0082F01LogK q11EdgeEndpoint0082F01LogPositive q11EdgeEndpoint0082F01LogValue q11EdgeEndpoint0082F01LogK_exact q11EdgeEndpoint0082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01LogArgument = N3.frac (23843689) (1562500) := by simp only [q11EdgeEndpoint0082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (23843689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F01LogPositive.lo = N3.frac (2996424786441) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F01LogPositive.hi = N3.frac (2996424786443) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F01LogValue.lo = N3.frac (2996424786441) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F01LogValue.hi = N3.frac (2996424786443) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2996424786441 : Int) * 1099511627776 = (2996424786441 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F01LogPositive.lo = q11EdgeEndpoint0082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2996424786443 : Int) * 1099511627776 = (2996424786443 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F01LogPositive.hi = q11EdgeEndpoint0082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082F01AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082F01AtanArgument = q11EdgeEndpoint0082F01AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F01AtanArgument = q11EdgeEndpoint0082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F01AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082F01AtanMagnitude = q11EdgeEndpoint0082F01AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082F01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F01AtanMagnitude = q11EdgeEndpoint0082F01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F01AtanIndex_exact : atIdx q11EdgeEndpoint0082F01AtanReduced = q11EdgeEndpoint0082F01AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082F01AtanIndex]
theorem q11EdgeEndpoint0082F01AtanRatio_exact : (q11EdgeEndpoint0082F01AtanReduced - (q11EdgeEndpoint0082F01AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082F01AtanReduced * ((q11EdgeEndpoint0082F01AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082F01AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F01AtanReduced - ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F01AtanReduced * ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082F01AtanReduced * ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F01AtanReduced - ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F01AtanReduced * ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082F01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F01AtanReduced - ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F01AtanReduced * ((q11EdgeEndpoint0082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082F01AtanDown_exact : rdn q11EdgeEndpoint0082F01AtanRatio = q11EdgeEndpoint0082F01AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082F01AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082F01AtanRatio) = q11EdgeEndpoint0082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082F01AtanUp_exact : rup q11EdgeEndpoint0082F01AtanRatio = q11EdgeEndpoint0082F01AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082F01AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082F01AtanRatio) = q11EdgeEndpoint0082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082F01AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082F01AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082F01AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082F01AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F01AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F01AtanH6_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082F01AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082F01AtanH5_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082F01AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH6)) = q11EdgeEndpoint0082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F01AtanDown ^ 2) 5 0 q11EdgeEndpoint0082F01AtanH6 q11EdgeEndpoint0082F01AtanH5 q11EdgeEndpoint0082F01AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082F01AtanH4_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082F01AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH5)) = q11EdgeEndpoint0082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F01AtanDown ^ 2) 4 1 q11EdgeEndpoint0082F01AtanH5 q11EdgeEndpoint0082F01AtanH4 q11EdgeEndpoint0082F01AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082F01AtanH3_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082F01AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH4)) = q11EdgeEndpoint0082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F01AtanDown ^ 2) 3 2 q11EdgeEndpoint0082F01AtanH4 q11EdgeEndpoint0082F01AtanH3 q11EdgeEndpoint0082F01AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082F01AtanH2_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082F01AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH3)) = q11EdgeEndpoint0082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F01AtanDown ^ 2) 2 3 q11EdgeEndpoint0082F01AtanH3 q11EdgeEndpoint0082F01AtanH2 q11EdgeEndpoint0082F01AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082F01AtanH1_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082F01AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH2)) = q11EdgeEndpoint0082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F01AtanDown ^ 2) 1 4 q11EdgeEndpoint0082F01AtanH2 q11EdgeEndpoint0082F01AtanH1 q11EdgeEndpoint0082F01AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082F01AtanH0_exact : hsum (-q11EdgeEndpoint0082F01AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082F01AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F01AtanDown ^ 2)) * q11EdgeEndpoint0082F01AtanH1)) = q11EdgeEndpoint0082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F01AtanDown ^ 2) 0 5 q11EdgeEndpoint0082F01AtanH1 q11EdgeEndpoint0082F01AtanH0 q11EdgeEndpoint0082F01AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082F01AtanP0_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F01AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F01AtanP1_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F01AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01AtanP0 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01AtanP0 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = q11EdgeEndpoint0082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01AtanDown ^ 2) 0 q11EdgeEndpoint0082F01AtanP0 q11EdgeEndpoint0082F01AtanP1 q11EdgeEndpoint0082F01AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082F01AtanP2_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F01AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01AtanP1 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01AtanP1 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = q11EdgeEndpoint0082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01AtanDown ^ 2) 1 q11EdgeEndpoint0082F01AtanP1 q11EdgeEndpoint0082F01AtanP2 q11EdgeEndpoint0082F01AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082F01AtanP3_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F01AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01AtanP2 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01AtanP2 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = q11EdgeEndpoint0082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01AtanDown ^ 2) 2 q11EdgeEndpoint0082F01AtanP2 q11EdgeEndpoint0082F01AtanP3 q11EdgeEndpoint0082F01AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082F01AtanP4_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F01AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01AtanP3 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01AtanP3 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = q11EdgeEndpoint0082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01AtanDown ^ 2) 3 q11EdgeEndpoint0082F01AtanP3 q11EdgeEndpoint0082F01AtanP4 q11EdgeEndpoint0082F01AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082F01AtanP5_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F01AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01AtanP4 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01AtanP4 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = q11EdgeEndpoint0082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01AtanDown ^ 2) 4 q11EdgeEndpoint0082F01AtanP4 q11EdgeEndpoint0082F01AtanP5 q11EdgeEndpoint0082F01AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082F01AtanP6_exact : (q11EdgeEndpoint0082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F01AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082F01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanDown) := pow_two q11EdgeEndpoint0082F01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F01AtanP5 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F01AtanP5 * (q11EdgeEndpoint0082F01AtanDown ^ 2)) = q11EdgeEndpoint0082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F01AtanDown ^ 2) 5 q11EdgeEndpoint0082F01AtanP5 q11EdgeEndpoint0082F01AtanP6 q11EdgeEndpoint0082F01AtanP5_exact hBridge19
def q11EdgeEndpoint0082F01AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F01AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F01AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F01AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082F01AtanSeries_exact : atser q11EdgeEndpoint0082F01AtanRatio = q11EdgeEndpoint0082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082F01AtanRatio q11EdgeEndpoint0082F01AtanDown q11EdgeEndpoint0082F01AtanUp q11EdgeEndpoint0082F01AtanH0 q11EdgeEndpoint0082F01AtanP6 q11EdgeEndpoint0082F01AtanSeries
    q11EdgeEndpoint0082F01AtanDown_exact q11EdgeEndpoint0082F01AtanUp_exact q11EdgeEndpoint0082F01AtanH0_exact q11EdgeEndpoint0082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanH0) - ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanH0) + ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082F01AtanUp - q11EdgeEndpoint0082F01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanH0) + ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F01AtanUp - q11EdgeEndpoint0082F01AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082F01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082F01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanH0) - ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanH0) + ((q11EdgeEndpoint0082F01AtanDown * q11EdgeEndpoint0082F01AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F01AtanUp - q11EdgeEndpoint0082F01AtanDown)) = q11EdgeEndpoint0082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082F01AtanShifted_exact : atanS q11EdgeEndpoint0082F01AtanReduced = q11EdgeEndpoint0082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082F01AtanReduced q11EdgeEndpoint0082F01AtanRatio q11EdgeEndpoint0082F01AtanIndex q11EdgeEndpoint0082F01AtanSeries q11EdgeEndpoint0082F01AtanShifted
    q11EdgeEndpoint0082F01AtanIndex_exact q11EdgeEndpoint0082F01AtanRatio_exact q11EdgeEndpoint0082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082F01AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082F01AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082F01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082F01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082F01AtanSeries.lo) = q11EdgeEndpoint0082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082F01AtanSeries.hi) = q11EdgeEndpoint0082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082F01AtanPositive_exact : atanP q11EdgeEndpoint0082F01AtanMagnitude = q11EdgeEndpoint0082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082F01AtanMagnitude q11EdgeEndpoint0082F01AtanReduced q11EdgeEndpoint0082F01AtanShifted q11EdgeEndpoint0082F01AtanPositive
    q11EdgeEndpoint0082F01AtanReduced_exact q11EdgeEndpoint0082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082F01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F01AtanShifted.lo = q11EdgeEndpoint0082F01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F01AtanShifted.hi = q11EdgeEndpoint0082F01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082F01AtanValue_exact : atanI q11EdgeEndpoint0082F01AtanArgument = q11EdgeEndpoint0082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082F01AtanArgument q11EdgeEndpoint0082F01AtanMagnitude q11EdgeEndpoint0082F01AtanPositive q11EdgeEndpoint0082F01AtanValue
    q11EdgeEndpoint0082F01AtanMagnitude_exact q11EdgeEndpoint0082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082F01AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082F01AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082F01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082F01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082F01AtanPositive.lo) = q11EdgeEndpoint0082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082F01AtanPositive.hi) = q11EdgeEndpoint0082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082F01 : EV := ⟨⟨((389371167533 : Rat) / 274877906944), ((1557484670137 : Rat) / 1099511627776)⟩, ⟨((2996424786441 : Rat) / 2199023255552), ((2996424786443 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082F01AtU_exact : edge q11EdgeEndpoint0082F01U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F01 := by
  refine q11Edge082_exact q11EdgeEndpoint0082F01U q11EdgeEndpoint0082Y q11EdgeEndpoint0082F01LogArgument q11EdgeEndpoint0082F01AtanArgument q11EdgeEndpoint0082F01LogValue q11EdgeEndpoint0082F01AtanValue q11EdgeEndpoint0082F01
    q11EdgeEndpoint0082F01LogArgument_exact q11EdgeEndpoint0082F01AtanArgument_exact q11EdgeEndpoint0082F01LogValue_exact q11EdgeEndpoint0082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F01U = N3.frac (4883) (1250) := by simp only [q11EdgeEndpoint0082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1250 ≤ (4883 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082F01LogValue.lo = N3.frac (2996424786441) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082F01LogValue.hi = N3.frac (2996424786443) (1099511627776) := by simp only [q11EdgeEndpoint0082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2996424786441 : Int) * (2199023255552 : Int) = (2996424786441 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) = N3.frac (2996424786441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2996424786443 : Int) * (2199023255552 : Int) = (2996424786443 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) = N3.frac (2996424786443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082F01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082F01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2996424786441 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797401530889 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) - (1 : Rat)) = N3.frac (797401530889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4883 : Int) * (797401530889 : Int) * (2748779069440000 : Int) = (3893711675330987 : Int) * 1250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) - (1 : Rat))) = N3.frac (3893711675330987) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3893711675330987 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (3893711675330987 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.lo)) = N3.frac (3893711675330987) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2996424786443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797401530891 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) - (1 : Rat)) = N3.frac (797401530891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4883 : Int) * (797401530891 : Int) * (2748779069440000 : Int) = (3893711675340753 : Int) * 1250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) - (1 : Rat))) = N3.frac (3893711675340753) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3893711675340753 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (3893711675340753 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.hi)) = N3.frac (3893711675340753) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt79 : (1557484670132 : Int) * 2748779069440000 ≤ (3893711675330987 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3893711675330987 : Int) * 1099511627776 < ((1557484670132 : Int)+1) * 2748779069440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.lo))) = N3.frac (1557484670132) 1099511627776 := root129_rdn_cert (1557484670132 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((1557484670137 : Int)-1) * 2748779069440000 < (3893711675340753 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3893711675340753 : Int) * 1099511627776 ≤ (1557484670137 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.hi))) = N3.frac (1557484670137) 1099511627776 := root129_rup_cert (1557484670137 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082F01.g.lo = N3.frac (389371167533) (274877906944) := by simp only [q11EdgeEndpoint0082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1557484670132 : Int) * 274877906944 = (389371167533 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.lo))) = q11EdgeEndpoint0082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082F01.g.hi = N3.frac (1557484670137) (1099511627776) := by simp only [q11EdgeEndpoint0082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1557484670137 : Int) * 1099511627776 = (1557484670137 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F01AtanValue.hi))) = q11EdgeEndpoint0082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082F01.l.lo = N3.frac (2996424786441) (2199023255552) := by simp only [q11EdgeEndpoint0082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2996424786441 : Int) * 2199023255552 = (2996424786441 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.lo) = q11EdgeEndpoint0082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082F01.l.hi = N3.frac (2996424786443) (2199023255552) := by simp only [q11EdgeEndpoint0082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2996424786443 : Int) * 2199023255552 = (2996424786443 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F01LogValue.hi) = q11EdgeEndpoint0082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082F01.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082F01AtanValue.lo = q11EdgeEndpoint0082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082F01.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082F01AtanValue.hi = q11EdgeEndpoint0082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082F01_exact : edge (q11EdgeEndpoint0082X + frequencyEdge 1) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F01 := by
  rw [q11EdgeEndpoint0082F01U_exact]
  exact q11EdgeEndpoint0082F01AtU_exact

end Li2Lean.P0.Q11Data
end
