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

def q11EdgeEndpointPi082F00U : Rat := ((1749 : Rat) / 5000)
def q11EdgeEndpointPi082F00LogArgument : Rat := ((3059001 : Rat) / 25000000)
def q11EdgeEndpointPi082F00AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F00U_exact : q11EdgeEndpointPi082X + frequencyEdge 0 = q11EdgeEndpointPi082F00U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 2 + (1 : Int) * 5000) * (5000 : Int) = (1749 : Int) * 5000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X + frequencyEdge 0) = N3.frac (1749) (5000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082F00U = N3.frac (1749) (5000) := by simp only [q11EdgeEndpointPi082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1749 : Int) * 5000 = (1749 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X + frequencyEdge 0) = q11EdgeEndpointPi082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082F00LogArgument_exact : q11EdgeEndpointPi082F00U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082F00LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082F00U = N3.frac (1749) (5000) := by simp only [q11EdgeEndpointPi082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1749 : Int) * (1749 : Int) * (25000000 : Int) = (3059001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00U * q11EdgeEndpointPi082F00U) = N3.frac (3059001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00U ^ 2) = (q11EdgeEndpointPi082F00U * q11EdgeEndpointPi082F00U) := pow_two q11EdgeEndpointPi082F00U
  have hBridge8 : (q11EdgeEndpointPi082F00U ^ 2) = N3.frac (3059001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3059001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (3059001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082F00U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (3059001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082F00LogArgument = N3.frac (3059001) (25000000) := by simp only [q11EdgeEndpointPi082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3059001 : Int) * 25000000 = (3059001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082F00U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082F00AtanArgument_exact : q11EdgeEndpointPi082F00U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F00AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082F00U = N3.frac (1749) (5000) := by simp only [q11EdgeEndpointPi082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082F00U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082F00U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082F00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082F00U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082F00AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082F00LogK : Int := -3
def q11EdgeEndpointPi082F00LogDown : Rat := ((1076290294041 : Rat) / 1099511627776)
def q11EdgeEndpointPi082F00LogUp : Rat := ((538145147021 : Rat) / 549755813888)
def q11EdgeEndpointPi082F00LogY : Rat := ((-23221333735 : Rat) / 2175801921817)
theorem q11EdgeEndpointPi082F00LogK_exact : logRed q11EdgeEndpointPi082F00LogArgument = q11EdgeEndpointPi082F00LogK := by
  have hBridge1 : q11EdgeEndpointPi082F00LogArgument = N3.frac (3059001) (25000000) := by simp only [q11EdgeEndpointPi082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2941001 : Int) * 3059001 + (-359861 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082F00LogArgument.num = (3059001 : Int) ∧ q11EdgeEndpointPi082F00LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (2941001) (-359861) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 21 ≤ 3059001 := by decide +kernel
  have hInt6 : (3059001 : Nat) < 2 ^ (21 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3059001 = 21 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3059001 : Int) * 8 * (3125000 : Int) = (3059001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082F00LogArgument / pow2z (-3 : Int)) = N3.frac (3059001) (3125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (3059001 : Int) * 3 ≤ (4 : Int) * 3125000 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082F00LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (3125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 3125000 ≤ (3059001 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082F00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (21 : Int) - 24 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082F00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3059001 : Int) - (Nat.log2 25000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpointPi082F00LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeEndpointPi082F00LogDown_exact : rdn (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK) = q11EdgeEndpointPi082F00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpointPi082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeEndpointPi082F00LogK]
  have hBridge9 : pow2z q11EdgeEndpointPi082F00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpointPi082F00LogArgument = N3.frac (3059001) (25000000) := by simp only [q11EdgeEndpointPi082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3059001 : Int) * 8 * (3125000 : Int) = (3059001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK) = N3.frac (3059001) (3125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125000 : Nat) := by decide +kernel
  have hInt18 : (1076290294041 : Int) * 3125000 ≤ (3059001 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (3059001 : Int) * 1099511627776 < ((1076290294041 : Int)+1) * 3125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK)) = N3.frac (1076290294041) 1099511627776 := root129_rdn_cert (1076290294041 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpointPi082F00LogDown = N3.frac (1076290294041) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1076290294041 : Int) * 1099511627776 = (1076290294041 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK)) = q11EdgeEndpointPi082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpointPi082F00LogUp_exact : rup (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK) = q11EdgeEndpointPi082F00LogUp := by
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
  have hBridge15 : pow2z q11EdgeEndpointPi082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeEndpointPi082F00LogK]
  have hBridge16 : pow2z q11EdgeEndpointPi082F00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpointPi082F00LogArgument = N3.frac (3059001) (25000000) := by simp only [q11EdgeEndpointPi082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3059001 : Int) * 8 * (3125000 : Int) = (3059001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK) = N3.frac (3059001) (3125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125000 : Nat) := by decide +kernel
  have hInt25 : ((1076290294042 : Int)-1) * 3125000 < (3059001 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (3059001 : Int) * 1099511627776 ≤ (1076290294042 : Int) * 3125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK)) = N3.frac (1076290294042) 1099511627776 := root129_rup_cert (1076290294042 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpointPi082F00LogUp = N3.frac (538145147021) (549755813888) := by simp only [q11EdgeEndpointPi082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1076290294042 : Int) * 549755813888 = (538145147021 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpointPi082F00LogArgument / pow2z q11EdgeEndpointPi082F00LogK)) = q11EdgeEndpointPi082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpointPi082F00LogY_exact : logCoordinate q11EdgeEndpointPi082F00LogDown = q11EdgeEndpointPi082F00LogY := by
  have hBridge1 : q11EdgeEndpointPi082F00LogDown = N3.frac (1076290294041) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1076290294041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-23221333735 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082F00LogDown - (1 : Rat)) = N3.frac (-23221333735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1076290294041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2175801921817 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082F00LogDown + (1 : Rat)) = N3.frac (2175801921817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-23221333735 : Int) * 1099511627776 * (2175801921817 : Int) = (-23221333735 : Int) * 1099511627776 * (2175801921817 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082F00LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F00LogDown + (1 : Rat))) = N3.frac (-23221333735) (2175801921817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082F00LogDown = ((q11EdgeEndpointPi082F00LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082F00LogDown = N3.frac (-23221333735) (2175801921817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-23221333735 : Int) * 2175801921817 = (-23221333735 : Int) * 2175801921817 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082F00LogDown = q11EdgeEndpointPi082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082F00LogH0 : Rat := ((1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132 : Rat) / 1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157)
def q11EdgeEndpointPi082F00LogH1 : Rat := ((116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711 : Rat) / 348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213)
def q11EdgeEndpointPi082F00LogH2 : Rat := ((73533410026107326597012606514141437461283777348695289859368529239849187824992 : Rat) / 367637136754927940934385858334201437771226365221329186306244134965496301930585)
def q11EdgeEndpointPi082F00LogH3 : Rat := ((2218968286147502555068239403120332890836921550891279 : Rat) / 15531401927512179966669848249272751136374401033784853)
def q11EdgeEndpointPi082F00LogH4 : Rat := ((52080107105871946627848404 : Rat) / 468677286295272507477567411)
def q11EdgeEndpointPi082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F00LogP1 : Rat := ((539230340432249050225 : Rat) / 4734114002982550580581489)
def q11EdgeEndpointPi082F00LogP2 : Rat := ((290769360042679204821846894420414572550625 : Rat) / 22411835393235468927373518397218977108765369457121)
def q11EdgeEndpointPi082F00LogP3 : Rat := ((156791661003081101839993292054865813341018236798257011980140625 : Rat) / 106100183767655971409635168350418885359661288664164267332249389600431833169)
def q11EdgeEndpointPi082F00LogP4 : Rat := ((84546820739629210144536185541448191593340586181401906867886040830424731718187890625 : Rat) / 502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641)
def q11EdgeEndpointPi082F00LogP5 : Rat := ((45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625 : Rat) / 2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449)
def q11EdgeEndpointPi082F00LogP6 : Rat := ((24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625 : Rat) / 11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561)
theorem q11EdgeEndpointPi082F00LogH6_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 6 0 = q11EdgeEndpointPi082F00LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082F00LogH5_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 5 1 = q11EdgeEndpointPi082F00LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (539230340432249050225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4734114002982550580581489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH6)) = q11EdgeEndpointPi082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 5 0 q11EdgeEndpointPi082F00LogH6 q11EdgeEndpointPi082F00LogH5 q11EdgeEndpointPi082F00LogH6_exact hBridge32
theorem q11EdgeEndpointPi082F00LogH4_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 4 2 = q11EdgeEndpointPi082F00LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH4 = N3.frac (52080107105871946627848404) (468677286295272507477567411) := by simp only [q11EdgeEndpointPi082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52075254032808056386396379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (539230340432249050225 : Int) * (1 : Int) * (52075254032808056386396379 : Int) = (539230340432249050225 : Int) * 4734114002982550580581489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH5) = N3.frac (539230340432249050225) (52075254032808056386396379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52075254032808056386396379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (468677286295272507477567411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52075254032808056386396379 + (539230340432249050225 : Int) * 9) * (468677286295272507477567411 : Int) = (52080107105871946627848404 : Int) * 9 * 52075254032808056386396379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH5)) = N3.frac (52080107105871946627848404) (468677286295272507477567411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (468677286295272507477567411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (468677286295272507477567411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52080107105871946627848404 : Int) * 468677286295272507477567411 = (52080107105871946627848404 : Int) * 468677286295272507477567411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH5)) = q11EdgeEndpointPi082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 4 1 q11EdgeEndpointPi082F00LogH5 q11EdgeEndpointPi082F00LogH4 q11EdgeEndpointPi082F00LogH5_exact hBridge32
theorem q11EdgeEndpointPi082F00LogH3_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 3 3 = q11EdgeEndpointPi082F00LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH3 = N3.frac (2218968286147502555068239403120332890836921550891279) (15531401927512179966669848249272751136374401033784853) := by simp only [q11EdgeEndpointPi082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F00LogH4 = N3.frac (52080107105871946627848404) (468677286295272507477567411) := by simp only [q11EdgeEndpointPi082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (468677286295272507477567411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2218771703930311423809978321324678733767771576254979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (539230340432249050225 : Int) * (52080107105871946627848404 : Int) * (2218771703930311423809978321324678733767771576254979 : Int) = (28083173884447322608725970807736724164282090900 : Int) * 4734114002982550580581489 * 468677286295272507477567411 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH4) = N3.frac (28083173884447322608725970807736724164282090900) (2218771703930311423809978321324678733767771576254979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2218771703930311423809978321324678733767771576254979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15531401927512179966669848249272751136374401033784853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2218771703930311423809978321324678733767771576254979 + (28083173884447322608725970807736724164282090900 : Int) * 7) * (15531401927512179966669848249272751136374401033784853 : Int) = (2218968286147502555068239403120332890836921550891279 : Int) * 7 * 2218771703930311423809978321324678733767771576254979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH4)) = N3.frac (2218968286147502555068239403120332890836921550891279) (15531401927512179966669848249272751136374401033784853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15531401927512179966669848249272751136374401033784853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15531401927512179966669848249272751136374401033784853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2218968286147502555068239403120332890836921550891279 : Int) * 15531401927512179966669848249272751136374401033784853 = (2218968286147502555068239403120332890836921550891279 : Int) * 15531401927512179966669848249272751136374401033784853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH4)) = q11EdgeEndpointPi082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 3 2 q11EdgeEndpointPi082F00LogH4 q11EdgeEndpointPi082F00LogH3 q11EdgeEndpointPi082F00LogH4_exact hBridge32
theorem q11EdgeEndpointPi082F00LogH2_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 2 4 = q11EdgeEndpointPi082F00LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH2 = N3.frac (73533410026107326597012606514141437461283777348695289859368529239849187824992) (367637136754927940934385858334201437771226365221329186306244134965496301930585) := by simp only [q11EdgeEndpointPi082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F00LogH3 = N3.frac (2218968286147502555068239403120332890836921550891279) (15531401927512179966669848249272751136374401033784853) := by simp only [q11EdgeEndpointPi082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15531401927512179966669848249272751136374401033784853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73527427350985588186877171666840287554245273044265837261248826993099260386117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (539230340432249050225 : Int) * (2218968286147502555068239403120332890836921550891279 : Int) * (73527427350985588186877171666840287554245273044265837261248826993099260386117 : Int) = (1196535024347682027086969460229981407700860885890519623940449349985487775 : Int) * 4734114002982550580581489 * 15531401927512179966669848249272751136374401033784853 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH3) = N3.frac (1196535024347682027086969460229981407700860885890519623940449349985487775) (73527427350985588186877171666840287554245273044265837261248826993099260386117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73527427350985588186877171666840287554245273044265837261248826993099260386117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (367637136754927940934385858334201437771226365221329186306244134965496301930585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 73527427350985588186877171666840287554245273044265837261248826993099260386117 + (1196535024347682027086969460229981407700860885890519623940449349985487775 : Int) * 5) * (367637136754927940934385858334201437771226365221329186306244134965496301930585 : Int) = (73533410026107326597012606514141437461283777348695289859368529239849187824992 : Int) * 5 * 73527427350985588186877171666840287554245273044265837261248826993099260386117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH3)) = N3.frac (73533410026107326597012606514141437461283777348695289859368529239849187824992) (367637136754927940934385858334201437771226365221329186306244134965496301930585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367637136754927940934385858334201437771226365221329186306244134965496301930585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (367637136754927940934385858334201437771226365221329186306244134965496301930585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (73533410026107326597012606514141437461283777348695289859368529239849187824992 : Int) * 367637136754927940934385858334201437771226365221329186306244134965496301930585 = (73533410026107326597012606514141437461283777348695289859368529239849187824992 : Int) * 367637136754927940934385858334201437771226365221329186306244134965496301930585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH3)) = q11EdgeEndpointPi082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 2 3 q11EdgeEndpointPi082F00LogH3 q11EdgeEndpointPi082F00LogH2 q11EdgeEndpointPi082F00LogH3_exact hBridge32
theorem q11EdgeEndpointPi082F00LogH1_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 1 5 = q11EdgeEndpointPi082F00LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH1 = N3.frac (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711) (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213) := by simp only [q11EdgeEndpointPi082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F00LogH2 = N3.frac (73533410026107326597012606514141437461283777348695289859368529239849187824992) (367637136754927940934385858334201437771226365221329186306244134965496301930585) := by simp only [q11EdgeEndpointPi082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (367637136754927940934385858334201437771226365221329186306244134965496301930585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (539230340432249050225 : Int) * (73533410026107326597012606514141437461283777348695289859368529239849187824992 : Int) * (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) = (7930289144304401848197707034075856523685214494035481535087950378389387936354849863374085103644640 : Int) * 4734114002982550580581489 * 367637136754927940934385858334201437771226365221329186306244134965496301930585 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH2) = N3.frac (7930289144304401848197707034075856523685214494035481535087950378389387936354849863374085103644640) (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 + (7930289144304401848197707034075856523685214494035481535087950378389387936354849863374085103644640 : Int) * 3) * (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) = (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711 : Int) * 3 * 348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH2)) = N3.frac (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711) (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711 : Int) * 348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 = (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711 : Int) * 348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH2)) = q11EdgeEndpointPi082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 1 4 q11EdgeEndpointPi082F00LogH2 q11EdgeEndpointPi082F00LogH1 q11EdgeEndpointPi082F00LogH2_exact hBridge32
theorem q11EdgeEndpointPi082F00LogH0_exact : hsum (q11EdgeEndpointPi082F00LogY ^ 2) 0 6 = q11EdgeEndpointPi082F00LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge8 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F00LogH0 = N3.frac (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132) (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157) := by simp only [q11EdgeEndpointPi082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F00LogH1 = N3.frac (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711) (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213) := by simp only [q11EdgeEndpointPi082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (539230340432249050225 : Int) * (116037004764338657057873249203601028025680816094607979631622987125901559354388378036388233458611240711 : Int) * (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) = (62570673581812839020799576308480216393328677208107072689370331039190702217645377108391000091893379658264647384838603709975 : Int) * 4734114002982550580581489 * 348087223425583057968075154489700856507471392640341832450263697526569509899356069559574578120522788213 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH1) = N3.frac (62570673581812839020799576308480216393328677208107072689370331039190702217645377108391000091893379658264647384838603709975) (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 + (62570673581812839020799576308480216393328677208107072689370331039190702217645377108391000091893379658264647384838603709975 : Int) * 1) * (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) = (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132 : Int) * 1 * 1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH1)) = N3.frac (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132) (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132 : Int) * 1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 = (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132 : Int) * 1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F00LogY ^ 2) * q11EdgeEndpointPi082F00LogH1)) = q11EdgeEndpointPi082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 0 5 q11EdgeEndpointPi082F00LogH1 q11EdgeEndpointPi082F00LogH0 q11EdgeEndpointPi082F00LogH1_exact hBridge32
theorem q11EdgeEndpointPi082F00LogP0_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F00LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F00LogP1_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F00LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP1 = N3.frac (539230340432249050225) (4734114002982550580581489) := by simp only [q11EdgeEndpointPi082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge10 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (539230340432249050225 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 1 * 4734114002982550580581489 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00LogP0 * (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (539230340432249050225 : Int) * 4734114002982550580581489 = (539230340432249050225 : Int) * 4734114002982550580581489 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00LogP0 * (q11EdgeEndpointPi082F00LogY ^ 2)) = q11EdgeEndpointPi082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 0 q11EdgeEndpointPi082F00LogP0 q11EdgeEndpointPi082F00LogP1 q11EdgeEndpointPi082F00LogP0_exact hBridge19
theorem q11EdgeEndpointPi082F00LogP2_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F00LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP2 = N3.frac (290769360042679204821846894420414572550625) (22411835393235468927373518397218977108765369457121) := by simp only [q11EdgeEndpointPi082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00LogP1 = N3.frac (539230340432249050225) (4734114002982550580581489) := by simp only [q11EdgeEndpointPi082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge10 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge9.trans hBridge8
  have hInt11 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22411835393235468927373518397218977108765369457121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (539230340432249050225 : Int) * (539230340432249050225 : Int) * (22411835393235468927373518397218977108765369457121 : Int) = (290769360042679204821846894420414572550625 : Int) * 4734114002982550580581489 * 4734114002982550580581489 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00LogP1 * (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (290769360042679204821846894420414572550625) (22411835393235468927373518397218977108765369457121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22411835393235468927373518397218977108765369457121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22411835393235468927373518397218977108765369457121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (290769360042679204821846894420414572550625 : Int) * 22411835393235468927373518397218977108765369457121 = (290769360042679204821846894420414572550625 : Int) * 22411835393235468927373518397218977108765369457121 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00LogP1 * (q11EdgeEndpointPi082F00LogY ^ 2)) = q11EdgeEndpointPi082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 1 q11EdgeEndpointPi082F00LogP1 q11EdgeEndpointPi082F00LogP2 q11EdgeEndpointPi082F00LogP1_exact hBridge19
theorem q11EdgeEndpointPi082F00LogP3_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F00LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP3 = N3.frac (156791661003081101839993292054865813341018236798257011980140625) (106100183767655971409635168350418885359661288664164267332249389600431833169) := by simp only [q11EdgeEndpointPi082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00LogP2 = N3.frac (290769360042679204821846894420414572550625) (22411835393235468927373518397218977108765369457121) := by simp only [q11EdgeEndpointPi082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge10 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge9.trans hBridge8
  have hInt11 : (22411835393235468927373518397218977108765369457121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106100183767655971409635168350418885359661288664164267332249389600431833169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (290769360042679204821846894420414572550625 : Int) * (539230340432249050225 : Int) * (106100183767655971409635168350418885359661288664164267332249389600431833169 : Int) = (156791661003081101839993292054865813341018236798257011980140625 : Int) * 22411835393235468927373518397218977108765369457121 * 4734114002982550580581489 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00LogP2 * (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (156791661003081101839993292054865813341018236798257011980140625) (106100183767655971409635168350418885359661288664164267332249389600431833169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106100183767655971409635168350418885359661288664164267332249389600431833169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (106100183767655971409635168350418885359661288664164267332249389600431833169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (156791661003081101839993292054865813341018236798257011980140625 : Int) * 106100183767655971409635168350418885359661288664164267332249389600431833169 = (156791661003081101839993292054865813341018236798257011980140625 : Int) * 106100183767655971409635168350418885359661288664164267332249389600431833169 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00LogP2 * (q11EdgeEndpointPi082F00LogY ^ 2)) = q11EdgeEndpointPi082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 2 q11EdgeEndpointPi082F00LogP2 q11EdgeEndpointPi082F00LogP3 q11EdgeEndpointPi082F00LogP2_exact hBridge19
theorem q11EdgeEndpointPi082F00LogP4_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F00LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP4 = N3.frac (84546820739629210144536185541448191593340586181401906867886040830424731718187890625) (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641) := by simp only [q11EdgeEndpointPi082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00LogP3 = N3.frac (156791661003081101839993292054865813341018236798257011980140625) (106100183767655971409635168350418885359661288664164267332249389600431833169) := by simp only [q11EdgeEndpointPi082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge10 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge9.trans hBridge8
  have hInt11 : (106100183767655971409635168350418885359661288664164267332249389600431833169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (156791661003081101839993292054865813341018236798257011980140625 : Int) * (539230340432249050225 : Int) * (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 : Int) = (84546820739629210144536185541448191593340586181401906867886040830424731718187890625 : Int) * 106100183767655971409635168350418885359661288664164267332249389600431833169 * 4734114002982550580581489 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00LogP3 * (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (84546820739629210144536185541448191593340586181401906867886040830424731718187890625) (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84546820739629210144536185541448191593340586181401906867886040830424731718187890625 : Int) * 502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 = (84546820739629210144536185541448191593340586181401906867886040830424731718187890625 : Int) * 502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00LogP3 * (q11EdgeEndpointPi082F00LogY ^ 2)) = q11EdgeEndpointPi082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 3 q11EdgeEndpointPi082F00LogP3 q11EdgeEndpointPi082F00LogP4 q11EdgeEndpointPi082F00LogP3_exact hBridge19
theorem q11EdgeEndpointPi082F00LogP5_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F00LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP5 = N3.frac (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625) (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449) := by simp only [q11EdgeEndpointPi082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00LogP4 = N3.frac (84546820739629210144536185541448191593340586181401906867886040830424731718187890625) (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641) := by simp only [q11EdgeEndpointPi082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge10 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge9.trans hBridge8
  have hInt11 : (502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84546820739629210144536185541448191593340586181401906867886040830424731718187890625 : Int) * (539230340432249050225 : Int) * (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 : Int) = (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625 : Int) * 502290365693482046129978577907216243156524376104389368615099130629970432755203563578029694257608641 * 4734114002982550580581489 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00LogP4 * (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625) (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625 : Int) * 2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 = (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625 : Int) * 2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00LogP4 * (q11EdgeEndpointPi082F00LogY ^ 2)) = q11EdgeEndpointPi082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 4 q11EdgeEndpointPi082F00LogP4 q11EdgeEndpointPi082F00LogP5 q11EdgeEndpointPi082F00LogP4_exact hBridge19
theorem q11EdgeEndpointPi082F00LogP6_exact : (q11EdgeEndpointPi082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F00LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082F00LogP6 = N3.frac (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625) (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561) := by simp only [q11EdgeEndpointPi082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00LogP5 = N3.frac (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625) (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449) := by simp only [q11EdgeEndpointPi082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge10 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge9.trans hBridge8
  have hInt11 : (2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45590210929894593424417754575460893618697544209661949728874258680891456131293901014138710580752431640625 : Int) * (539230340432249050225 : Int) * (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 : Int) = (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625 : Int) * 2377899853792739485152160706731934662201524345757657246163030260548534823677007221152414731540774578725752230511724371046449 * 4734114002982550580581489 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00LogP5 * (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625) (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625 : Int) * 11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 = (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625 : Int) * 11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00LogP5 * (q11EdgeEndpointPi082F00LogY ^ 2)) = q11EdgeEndpointPi082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00LogY ^ 2) 5 q11EdgeEndpointPi082F00LogP5 q11EdgeEndpointPi082F00LogP6 q11EdgeEndpointPi082F00LogP5_exact hBridge19
def q11EdgeEndpointPi082F00LogPositive : QI := ⟨((-2309840209845 : Rat) / 1099511627776), ((-2309840209843 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082F00LogPositive_exact : logPos q11EdgeEndpointPi082F00LogArgument q11EdgeEndpointPi082F00LogK = q11EdgeEndpointPi082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082F00LogArgument q11EdgeEndpointPi082F00LogK q11EdgeEndpointPi082F00LogDown q11EdgeEndpointPi082F00LogUp q11EdgeEndpointPi082F00LogY q11EdgeEndpointPi082F00LogH0 q11EdgeEndpointPi082F00LogP6 q11EdgeEndpointPi082F00LogPositive
    q11EdgeEndpointPi082F00LogDown_exact q11EdgeEndpointPi082F00LogUp_exact q11EdgeEndpointPi082F00LogY_exact q11EdgeEndpointPi082F00LogH0_exact q11EdgeEndpointPi082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00LogDown = N3.frac (1076290294041) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F00LogUp = N3.frac (538145147021) (549755813888) := by simp only [q11EdgeEndpointPi082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F00LogY = N3.frac (-23221333735) (2175801921817) := by simp only [q11EdgeEndpointPi082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F00LogH0 = N3.frac (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132) (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157) := by simp only [q11EdgeEndpointPi082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082F00LogP6 = N3.frac (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625) (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561) := by simp only [q11EdgeEndpointPi082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1076290294041 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2175801921817 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-23221333735 : Int) * 1 < (0 : Int) * 2175801921817 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082F00LogY) = N3.frac (23221333735) (2175801921817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23221333735) (2175801921817))
  have hInt18 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-23221333735 : Int) * (1647947169351950276049468169341539201122049700287264578663669340891173823510383649635731799957848676436604560392009827738899132 : Int) * (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) = (-38267531197170201033270077729539376987840402557627296151393226084521429671630607966078639307773463048162425067085822637324837185673818020 : Int) * 2175801921817 * 1647884598678368463210447369765230720905656371610056471590979970560134632808166004258623408957756783056946295744624989135189157 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0) = N3.frac (-38267531197170201033270077729539376987840402557627296151393226084521429671630607966078639307773463048162425067085822637324837185673818020) (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38267531197170201033270077729539376987840402557627296151393226084521429671630607966078639307773463048162425067085822637324837185673818020 : Int) * (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) = (-76535062394340402066540155459078753975680805115254592302786452169042859343261215932157278615546926096324850134171645274649674371347636040 : Int) * 1 * 3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) = N3.frac (-76535062394340402066540155459078753975680805115254592302786452169042859343261215932157278615546926096324850134171645274649674371347636040) (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24493543998847466851132371754753467134682955142779167002112782619839682400785652568446995144099539223079276375973942347719813679592403189857973133199689191633337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23221333735 : Int) * (24583624960105103150414902168829438061584226479652821223530100364372645966038988152849403327317353114337373305019394775390625 : Int) * (24493543998847466851132371754753467134682955142779167002112782619839682400785652568446995144099539223079276375973942347719813679592403189857973133199689191633337 : Int) = (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * 2175801921817 * 11257248995530367684505809091301110726011693635060272245374371188161489420827529323442905300590864581967863798253442954169885019618753764685848582561 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) = N3.frac (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375) (24493543998847466851132371754753467134682955142779167002112782619839682400785652568446995144099539223079276375973942347719813679592403189857973133199689191633337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2175801921817 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-23221333735 : Int) * (-23221333735 : Int) * (4734114002982550580581489 : Int) = (539230340432249050225 : Int) * 2175801921817 * 2175801921817 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) = N3.frac (539230340432249050225) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082F00LogY ^ 2) = (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogY) := pow_two q11EdgeEndpointPi082F00LogY
  have hBridge39 : (q11EdgeEndpointPi082F00LogY ^ 2) = N3.frac (539230340432249050225) (4734114002982550580581489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4734114002982550580581489 - (539230340432249050225 : Int) * 1) * (4734114002982550580581489 : Int) = (4733574772642118331531264 : Int) * 1 * 4734114002982550580581489 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2)) = N3.frac (4733574772642118331531264) (4734114002982550580581489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24493543998847466851132371754753467134682955142779167002112782619839682400785652568446995144099539223079276375973942347719813679592403189857973133199689191633337 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4734114002982550580581489 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24490754107843454315892484366319149238400273587705448197907288951187901117280464721128803672836262167295058160902255767236715141601465101736237775132924850470912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4733574772642118331531264 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * 4734114002982550580581489 * (24490754107843454315892484366319149238400273587705448197907288951187901117280464721128803672836262167295058160902255767236715141601465101736237775132924850470912 : Int) = (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * 24493543998847466851132371754753467134682955142779167002112782619839682400785652568446995144099539223079276375973942347719813679592403189857973133199689191633337 * (4733574772642118331531264 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))) = N3.frac (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375) (24490754107843454315892484366319149238400273587705448197907288951187901117280464721128803672836262167295058160902255767236715141601465101736237775132924850470912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24490754107843454315892484366319149238400273587705448197907288951187901117280464721128803672836262167295058160902255767236715141601465101736237775132924850470912 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * (12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 : Int) = (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * 1 * 24490754107843454315892484366319149238400273587705448197907288951187901117280464721128803672836262167295058160902255767236715141601465101736237775132924850470912 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2)))) = N3.frac (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375) (12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge61 : (q11EdgeEndpointPi082F00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeEndpointPi082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeEndpointPi082F00LogK : Rat) = N3.frac (-3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeEndpointPi082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((538145147021 : Int) * 1099511627776 - (1076290294041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082F00LogUp - q11EdgeEndpointPi082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1076290294041 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1076290294041 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1076290294041 : Int) = (1 : Int) * 1099511627776 * (1076290294041 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F00LogUp - q11EdgeEndpointPi082F00LogDown) / q11EdgeEndpointPi082F00LogDown) = N3.frac (1) (1076290294041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-76535062394340402066540155459078753975680805115254592302786452169042859343261215932157278615546926096324850134171645274649674371347636040 : Int) * 12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 - (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * 3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269) * (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 : Int) = (-20126913365135567187267054590724192725203999464064355153087608637976234947380309149506988154416866496847708199279872014768375984704145237474759414814460414888795 : Int) * 3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 * 12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) = N3.frac (-20126913365135567187267054590724192725203999464064355153087608637976234947380309149506988154416866496847708199279872014768375984704145237474759414814460414888795) (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082F00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (449606911254869933682375263263362524832921282351808431443896591482512566096924730188111754133317991943769330594414161223704115367725566109106614276226809856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-20126913365135567187267054590724192725203999464064355153087608637976234947380309149506988154416866496847708199279872014768375984704145237474759414814460414888795 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112) * (449606911254869933682375263263362524832921282351808431443896591482512566096924730188111754133317991943769330594414161223704115367725566109106614276226809856000000000000000000000 : Int) = (-944528548862167649933002161506625662665107687966431827696081918791708325038192105567797614206088745753777943625568848589656094706966335132025377789817746219277670904713812555799 : Int) * 942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogK : Rat) * L2.hi)) = N3.frac (-944528548862167649933002161506625662665107687966431827696081918791708325038192105567797614206088745753777943625568848589656094706966335132025377789817746219277670904713812555799) (449606911254869933682375263263362524832921282351808431443896591482512566096924730188111754133317991943769330594414161223704115367725566109106614276226809856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-76535062394340402066540155459078753975680805115254592302786452169042859343261215932157278615546926096324850134171645274649674371347636040 : Int) * 12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 + (570864559614676660932384346979763695520558805895842348565883495379142315882392819919027185859255698924869758899135316727061068115234375 : Int) * 3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269) * (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 : Int) = (-20126913365135567187266966677582012064998215876874920269478498471920126987658630003448699766500220608353440669093249689390741554761274770635983447409970668795045 : Int) * 3585470476737029880519336248847521822652935492094971989411552283507095016030267211557078619505151141544571294432514300408307312622420138269 * 12245377053921727157946242183159574619200136793852724098953644475593950558640232360564401836418131083647529080451127883618357570800732550868118887566462425235456 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) = N3.frac (-20126913365135567187266966677582012064998215876874920269478498471920126987658630003448699766500220608353440669093249689390741554761274770635983447409970668795045) (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1076290294041 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (314298011050657663720620216034429081892803511042219918539810208206911397671765963921152980468065364480286579731578949012871177650552135472281718114205868914376704 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-20126913365135567187266966677582012064998215876874920269478498471920126987658630003448699766500220608353440669093249689390741554761274770635983447409970668795045 : Int) * 1076290294041 + (1 : Int) * 942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112) * (314298011050657663720620216034429081892803511042219918539810208206911397671765963921152980468065364480286579731578949012871177650552135472281718114205868914376704 : Int) = (-6708971121419835989813439080303236155650263031310246645854457547494633374581186602696193558058342864083197580419484995515611839392844491342785498951419024342071 : Int) * 942894033151972991161860648103287245678410533126659755619430624620734193015297891763458941404196093440859739194736847038613532951656406416845154342617606743130112 * 1076290294041 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogUp - q11EdgeEndpointPi082F00LogDown) / q11EdgeEndpointPi082F00LogDown)) = N3.frac (-6708971121419835989813439080303236155650263031310246645854457547494633374581186602696193558058342864083197580419484995515611839392844491342785498951419024342071) (314298011050657663720620216034429081892803511042219918539810208206911397671765963921152980468065364480286579731578949012871177650552135472281718114205868914376704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082F00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (314298011050657663720620216034429081892803511042219918539810208206911397671765963921152980468065364480286579731578949012871177650552135472281718114205868914376704 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (149868970418289977894125087754454174944307094117269477147965530494170855365641576729370584711105997314589776864804720407901371789241855369702204758742269952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6708971121419835989813439080303236155650263031310246645854457547494633374581186602696193558058342864083197580419484995515611839392844491342785498951419024342071 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 314298011050657663720620216034429081892803511042219918539810208206911397671765963921152980468065364480286579731578949012871177650552135472281718114205868914376704) * (149868970418289977894125087754454174944307094117269477147965530494170855365641576729370584711105997314589776864804720407901371789241855369702204758742269952000000000000000000000 : Int) = (-314842849620583304114602395623314002112979432061471138535171210060595891186396218833992845562019299468221414843879533870848073743628508464532699833847156136534609576882446385827 : Int) * 314298011050657663720620216034429081892803511042219918539810208206911397671765963921152980468065364480286579731578949012871177650552135472281718114205868914376704 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogUp - q11EdgeEndpointPi082F00LogDown) / q11EdgeEndpointPi082F00LogDown)) + ((q11EdgeEndpointPi082F00LogK : Rat) * L2.lo)) = N3.frac (-314842849620583304114602395623314002112979432061471138535171210060595891186396218833992845562019299468221414843879533870848073743628508464532699833847156136534609576882446385827) (149868970418289977894125087754454174944307094117269477147965530494170855365641576729370584711105997314589776864804720407901371789241855369702204758742269952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (449606911254869933682375263263362524832921282351808431443896591482512566096924730188111754133317991943769330594414161223704115367725566109106614276226809856000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-2309840209845 : Int) * 449606911254869933682375263263362524832921282351808431443896591482512566096924730188111754133317991943769330594414161223704115367725566109106614276226809856000000000000000000000 ≤ (-944528548862167649933002161506625662665107687966431827696081918791708325038192105567797614206088745753777943625568848589656094706966335132025377789817746219277670904713812555799 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-944528548862167649933002161506625662665107687966431827696081918791708325038192105567797614206088745753777943625568848589656094706966335132025377789817746219277670904713812555799 : Int) * 1099511627776 < ((-2309840209845 : Int)+1) * 449606911254869933682375263263362524832921282351808431443896591482512566096924730188111754133317991943769330594414161223704115367725566109106614276226809856000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogK : Rat) * L2.hi))) = N3.frac (-2309840209845) 1099511627776 := root129_rdn_cert (-2309840209845 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (149868970418289977894125087754454174944307094117269477147965530494170855365641576729370584711105997314589776864804720407901371789241855369702204758742269952000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-2309840209843 : Int)-1) * 149868970418289977894125087754454174944307094117269477147965530494170855365641576729370584711105997314589776864804720407901371789241855369702204758742269952000000000000000000000 < (-314842849620583304114602395623314002112979432061471138535171210060595891186396218833992845562019299468221414843879533870848073743628508464532699833847156136534609576882446385827 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-314842849620583304114602395623314002112979432061471138535171210060595891186396218833992845562019299468221414843879533870848073743628508464532699833847156136534609576882446385827 : Int) * 1099511627776 ≤ (-2309840209843 : Int) * 149868970418289977894125087754454174944307094117269477147965530494170855365641576729370584711105997314589776864804720407901371789241855369702204758742269952000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogUp - q11EdgeEndpointPi082F00LogDown) / q11EdgeEndpointPi082F00LogDown)) + ((q11EdgeEndpointPi082F00LogK : Rat) * L2.lo))) = N3.frac (-2309840209843) 1099511627776 := root129_rup_cert (-2309840209843 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082F00LogPositive.lo = N3.frac (-2309840209845) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082F00LogPositive.hi = N3.frac (-2309840209843) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-2309840209845 : Int) * 1099511627776 = (-2309840209845 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-2309840209843 : Int) * 1099511627776 = (-2309840209843 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F00LogY * q11EdgeEndpointPi082F00LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F00LogY) * q11EdgeEndpointPi082F00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F00LogY ^ 2))))) + ((q11EdgeEndpointPi082F00LogUp - q11EdgeEndpointPi082F00LogDown) / q11EdgeEndpointPi082F00LogDown)) + ((q11EdgeEndpointPi082F00LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082F00LogValue : QI := ⟨((-2309840209845 : Rat) / 1099511627776), ((-2309840209843 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082F00LogValue_exact : logI q11EdgeEndpointPi082F00LogArgument = q11EdgeEndpointPi082F00LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082F00LogArgument q11EdgeEndpointPi082F00LogK q11EdgeEndpointPi082F00LogPositive q11EdgeEndpointPi082F00LogValue q11EdgeEndpointPi082F00LogK_exact q11EdgeEndpointPi082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00LogArgument = N3.frac (3059001) (25000000) := by simp only [q11EdgeEndpointPi082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (3059001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F00LogPositive.lo = N3.frac (-2309840209845) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F00LogPositive.hi = N3.frac (-2309840209843) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F00LogValue.lo = N3.frac (-2309840209845) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F00LogValue.hi = N3.frac (-2309840209843) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2309840209845 : Int) * 1099511627776 = (-2309840209845 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F00LogPositive.lo = q11EdgeEndpointPi082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-2309840209843 : Int) * 1099511627776 = (-2309840209843 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F00LogPositive.hi = q11EdgeEndpointPi082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082F00AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082F00AtanArgument = q11EdgeEndpointPi082F00AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F00AtanArgument = q11EdgeEndpointPi082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F00AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082F00AtanMagnitude = q11EdgeEndpointPi082F00AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F00AtanMagnitude = q11EdgeEndpointPi082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F00AtanIndex_exact : atIdx q11EdgeEndpointPi082F00AtanReduced = q11EdgeEndpointPi082F00AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082F00AtanIndex]
theorem q11EdgeEndpointPi082F00AtanRatio_exact : (q11EdgeEndpointPi082F00AtanReduced - (q11EdgeEndpointPi082F00AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082F00AtanReduced * ((q11EdgeEndpointPi082F00AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082F00AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F00AtanReduced - ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F00AtanReduced * ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082F00AtanReduced * ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F00AtanReduced - ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F00AtanReduced * ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082F00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F00AtanReduced - ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F00AtanReduced * ((q11EdgeEndpointPi082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082F00AtanDown_exact : rdn q11EdgeEndpointPi082F00AtanRatio = q11EdgeEndpointPi082F00AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082F00AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082F00AtanRatio) = q11EdgeEndpointPi082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082F00AtanUp_exact : rup q11EdgeEndpointPi082F00AtanRatio = q11EdgeEndpointPi082F00AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082F00AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082F00AtanRatio) = q11EdgeEndpointPi082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082F00AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082F00AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082F00AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082F00AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F00AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F00AtanH6_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082F00AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082F00AtanH5_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082F00AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH6)) = q11EdgeEndpointPi082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F00AtanDown ^ 2) 5 0 q11EdgeEndpointPi082F00AtanH6 q11EdgeEndpointPi082F00AtanH5 q11EdgeEndpointPi082F00AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082F00AtanH4_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082F00AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH5)) = q11EdgeEndpointPi082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F00AtanDown ^ 2) 4 1 q11EdgeEndpointPi082F00AtanH5 q11EdgeEndpointPi082F00AtanH4 q11EdgeEndpointPi082F00AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082F00AtanH3_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082F00AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH4)) = q11EdgeEndpointPi082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F00AtanDown ^ 2) 3 2 q11EdgeEndpointPi082F00AtanH4 q11EdgeEndpointPi082F00AtanH3 q11EdgeEndpointPi082F00AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082F00AtanH2_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082F00AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH3)) = q11EdgeEndpointPi082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F00AtanDown ^ 2) 2 3 q11EdgeEndpointPi082F00AtanH3 q11EdgeEndpointPi082F00AtanH2 q11EdgeEndpointPi082F00AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082F00AtanH1_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082F00AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH2)) = q11EdgeEndpointPi082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F00AtanDown ^ 2) 1 4 q11EdgeEndpointPi082F00AtanH2 q11EdgeEndpointPi082F00AtanH1 q11EdgeEndpointPi082F00AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082F00AtanH0_exact : hsum (-q11EdgeEndpointPi082F00AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082F00AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F00AtanDown ^ 2)) * q11EdgeEndpointPi082F00AtanH1)) = q11EdgeEndpointPi082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F00AtanDown ^ 2) 0 5 q11EdgeEndpointPi082F00AtanH1 q11EdgeEndpointPi082F00AtanH0 q11EdgeEndpointPi082F00AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082F00AtanP0_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F00AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F00AtanP1_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F00AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00AtanP0 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00AtanP0 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = q11EdgeEndpointPi082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00AtanDown ^ 2) 0 q11EdgeEndpointPi082F00AtanP0 q11EdgeEndpointPi082F00AtanP1 q11EdgeEndpointPi082F00AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082F00AtanP2_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F00AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00AtanP1 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00AtanP1 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = q11EdgeEndpointPi082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00AtanDown ^ 2) 1 q11EdgeEndpointPi082F00AtanP1 q11EdgeEndpointPi082F00AtanP2 q11EdgeEndpointPi082F00AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082F00AtanP3_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F00AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00AtanP2 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00AtanP2 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = q11EdgeEndpointPi082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00AtanDown ^ 2) 2 q11EdgeEndpointPi082F00AtanP2 q11EdgeEndpointPi082F00AtanP3 q11EdgeEndpointPi082F00AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082F00AtanP4_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F00AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00AtanP3 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00AtanP3 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = q11EdgeEndpointPi082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00AtanDown ^ 2) 3 q11EdgeEndpointPi082F00AtanP3 q11EdgeEndpointPi082F00AtanP4 q11EdgeEndpointPi082F00AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082F00AtanP5_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F00AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00AtanP4 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00AtanP4 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = q11EdgeEndpointPi082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00AtanDown ^ 2) 4 q11EdgeEndpointPi082F00AtanP4 q11EdgeEndpointPi082F00AtanP5 q11EdgeEndpointPi082F00AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082F00AtanP6_exact : (q11EdgeEndpointPi082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F00AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082F00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanDown) := pow_two q11EdgeEndpointPi082F00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F00AtanP5 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F00AtanP5 * (q11EdgeEndpointPi082F00AtanDown ^ 2)) = q11EdgeEndpointPi082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F00AtanDown ^ 2) 5 q11EdgeEndpointPi082F00AtanP5 q11EdgeEndpointPi082F00AtanP6 q11EdgeEndpointPi082F00AtanP5_exact hBridge19
def q11EdgeEndpointPi082F00AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F00AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F00AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F00AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082F00AtanSeries_exact : atser q11EdgeEndpointPi082F00AtanRatio = q11EdgeEndpointPi082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082F00AtanRatio q11EdgeEndpointPi082F00AtanDown q11EdgeEndpointPi082F00AtanUp q11EdgeEndpointPi082F00AtanH0 q11EdgeEndpointPi082F00AtanP6 q11EdgeEndpointPi082F00AtanSeries
    q11EdgeEndpointPi082F00AtanDown_exact q11EdgeEndpointPi082F00AtanUp_exact q11EdgeEndpointPi082F00AtanH0_exact q11EdgeEndpointPi082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanH0) - ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanH0) + ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082F00AtanUp - q11EdgeEndpointPi082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanH0) + ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F00AtanUp - q11EdgeEndpointPi082F00AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082F00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082F00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanH0) - ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanH0) + ((q11EdgeEndpointPi082F00AtanDown * q11EdgeEndpointPi082F00AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F00AtanUp - q11EdgeEndpointPi082F00AtanDown)) = q11EdgeEndpointPi082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082F00AtanShifted_exact : atanS q11EdgeEndpointPi082F00AtanReduced = q11EdgeEndpointPi082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082F00AtanReduced q11EdgeEndpointPi082F00AtanRatio q11EdgeEndpointPi082F00AtanIndex q11EdgeEndpointPi082F00AtanSeries q11EdgeEndpointPi082F00AtanShifted
    q11EdgeEndpointPi082F00AtanIndex_exact q11EdgeEndpointPi082F00AtanRatio_exact q11EdgeEndpointPi082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082F00AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082F00AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082F00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082F00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082F00AtanSeries.lo) = q11EdgeEndpointPi082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082F00AtanSeries.hi) = q11EdgeEndpointPi082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082F00AtanPositive_exact : atanP q11EdgeEndpointPi082F00AtanMagnitude = q11EdgeEndpointPi082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082F00AtanMagnitude q11EdgeEndpointPi082F00AtanReduced q11EdgeEndpointPi082F00AtanShifted q11EdgeEndpointPi082F00AtanPositive
    q11EdgeEndpointPi082F00AtanReduced_exact q11EdgeEndpointPi082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F00AtanShifted.lo = q11EdgeEndpointPi082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F00AtanShifted.hi = q11EdgeEndpointPi082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082F00AtanValue_exact : atanI q11EdgeEndpointPi082F00AtanArgument = q11EdgeEndpointPi082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082F00AtanArgument q11EdgeEndpointPi082F00AtanMagnitude q11EdgeEndpointPi082F00AtanPositive q11EdgeEndpointPi082F00AtanValue
    q11EdgeEndpointPi082F00AtanMagnitude_exact q11EdgeEndpointPi082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082F00AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082F00AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082F00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082F00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082F00AtanPositive.lo) = q11EdgeEndpointPi082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082F00AtanPositive.hi) = q11EdgeEndpointPi082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082F00 : EV := ⟨⟨((-394300110049 : Rat) / 549755813888), ((-788600220097 : Rat) / 1099511627776)⟩, ⟨((-2309840209845 : Rat) / 2199023255552), ((-2309840209843 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082F00AtU_exact : edge q11EdgeEndpointPi082F00U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F00 := by
  refine q11Edge082_exact q11EdgeEndpointPi082F00U q11EdgeEndpointPi082Y q11EdgeEndpointPi082F00LogArgument q11EdgeEndpointPi082F00AtanArgument q11EdgeEndpointPi082F00LogValue q11EdgeEndpointPi082F00AtanValue q11EdgeEndpointPi082F00
    q11EdgeEndpointPi082F00LogArgument_exact q11EdgeEndpointPi082F00AtanArgument_exact q11EdgeEndpointPi082F00LogValue_exact q11EdgeEndpointPi082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F00U = N3.frac (1749) (5000) := by simp only [q11EdgeEndpointPi082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5000 ≤ (1749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpointPi082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082F00LogValue.lo = N3.frac (-2309840209845) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082F00LogValue.hi = N3.frac (-2309840209843) (1099511627776) := by simp only [q11EdgeEndpointPi082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2309840209845 : Int) * (2199023255552 : Int) = (-2309840209845 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) = N3.frac (-2309840209845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-2309840209843 : Int) * (2199023255552 : Int) = (-2309840209843 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) = N3.frac (-2309840209843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082F00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082F00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2309840209845 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4508863465397 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) - (1 : Rat)) = N3.frac (-4508863465397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1749 : Int) * (-4508863465397 : Int) * (10995116277760000 : Int) = (-7886002200979353 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) - (1 : Rat))) = N3.frac (-7886002200979353) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-7886002200979353 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (-7886002200979353 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.lo)) = N3.frac (-7886002200979353) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2309840209843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4508863465395 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) - (1 : Rat)) = N3.frac (-4508863465395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2199023255552000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1749 : Int) * (-4508863465395 : Int) * (2199023255552000 : Int) = (-1577200440195171 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) - (1 : Rat))) = N3.frac (-1577200440195171) (2199023255552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199023255552000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2199023255552000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1577200440195171 : Int) * 1 + (0 : Int) * 2199023255552000) * (2199023255552000 : Int) = (-1577200440195171 : Int) * 2199023255552000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.hi)) = N3.frac (-1577200440195171) (2199023255552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (-788600220098 : Int) * 10995116277760000 ≤ (-7886002200979353 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-7886002200979353 : Int) * 1099511627776 < ((-788600220098 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.lo))) = N3.frac (-788600220098) 1099511627776 := root129_rdn_cert (-788600220098 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199023255552000 : Nat) := by decide +kernel
  have hInt83 : ((-788600220097 : Int)-1) * 2199023255552000 < (-1577200440195171 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1577200440195171 : Int) * 1099511627776 ≤ (-788600220097 : Int) * 2199023255552000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.hi))) = N3.frac (-788600220097) 1099511627776 := root129_rup_cert (-788600220097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082F00.g.lo = N3.frac (-394300110049) (549755813888) := by simp only [q11EdgeEndpointPi082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-788600220098 : Int) * 549755813888 = (-394300110049 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.lo))) = q11EdgeEndpointPi082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082F00.g.hi = N3.frac (-788600220097) (1099511627776) := by simp only [q11EdgeEndpointPi082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-788600220097 : Int) * 1099511627776 = (-788600220097 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F00AtanValue.hi))) = q11EdgeEndpointPi082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082F00.l.lo = N3.frac (-2309840209845) (2199023255552) := by simp only [q11EdgeEndpointPi082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2309840209845 : Int) * 2199023255552 = (-2309840209845 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.lo) = q11EdgeEndpointPi082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082F00.l.hi = N3.frac (-2309840209843) (2199023255552) := by simp only [q11EdgeEndpointPi082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2309840209843 : Int) * 2199023255552 = (-2309840209843 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F00LogValue.hi) = q11EdgeEndpointPi082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082F00.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082F00AtanValue.lo = q11EdgeEndpointPi082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082F00.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082F00AtanValue.hi = q11EdgeEndpointPi082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082F00_exact : edge (q11EdgeEndpointPi082X + frequencyEdge 0) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F00 := by
  rw [q11EdgeEndpointPi082F00U_exact]
  exact q11EdgeEndpointPi082F00AtU_exact

end Li2Lean.P0.Q11Data
end
