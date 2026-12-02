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

def q11EdgeEndpointPi082P02U : Rat := ((-3251 : Rat) / 5000)
def q11EdgeEndpointPi082P02LogArgument : Rat := ((10569001 : Rat) / 25000000)
def q11EdgeEndpointPi082P02AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P02U_exact : q11EdgeEndpointPi082X - pinnedEdge 2 = q11EdgeEndpointPi082P02U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (16 : Int) * 5000) * (5000 : Int) = (-3251 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 2) = N3.frac (-3251) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P02U = N3.frac (-3251) (5000) := by simp only [q11EdgeEndpointPi082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3251 : Int) * 5000 = (-3251 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 2) = q11EdgeEndpointPi082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P02LogArgument_exact : q11EdgeEndpointPi082P02U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P02LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P02U = N3.frac (-3251) (5000) := by simp only [q11EdgeEndpointPi082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3251 : Int) * (-3251 : Int) * (25000000 : Int) = (10569001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02U * q11EdgeEndpointPi082P02U) = N3.frac (10569001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02U ^ 2) = (q11EdgeEndpointPi082P02U * q11EdgeEndpointPi082P02U) := pow_two q11EdgeEndpointPi082P02U
  have hBridge8 : (q11EdgeEndpointPi082P02U ^ 2) = N3.frac (10569001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10569001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (10569001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P02U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (10569001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P02LogArgument = N3.frac (10569001) (25000000) := by simp only [q11EdgeEndpointPi082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10569001 : Int) * 25000000 = (10569001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P02U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P02AtanArgument_exact : q11EdgeEndpointPi082P02U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P02AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P02U = N3.frac (-3251) (5000) := by simp only [q11EdgeEndpointPi082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P02U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P02U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P02U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P02AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P02LogK : Int := -1
def q11EdgeEndpointPi082P02LogDown : Rat := ((464829579739 : Rat) / 549755813888)
def q11EdgeEndpointPi082P02LogUp : Rat := ((929659159479 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P02LogY : Rat := ((-84926234149 : Rat) / 1014585393627)
theorem q11EdgeEndpointPi082P02LogK_exact : logRed q11EdgeEndpointPi082P02LogArgument = q11EdgeEndpointPi082P02LogK := by
  have hBridge1 : q11EdgeEndpointPi082P02LogArgument = N3.frac (10569001) (25000000) := by simp only [q11EdgeEndpointPi082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (431001 : Int) * 10569001 + (-182210 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P02LogArgument.num = (10569001 : Int) ∧ q11EdgeEndpointPi082P02LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (431001) (-182210) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 23 ≤ 10569001 := by decide +kernel
  have hInt6 : (10569001 : Nat) < 2 ^ (23 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10569001 = 23 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10569001 : Int) * 2 * (12500000 : Int) = (10569001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P02LogArgument / pow2z (-1 : Int)) = N3.frac (10569001) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (12500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (10569001 : Int) * 3 ≤ (4 : Int) * 12500000 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (12500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 12500000 ≤ (10569001 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (23 : Int) - 24 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10569001 : Int) - (Nat.log2 25000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpointPi082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeEndpointPi082P02LogDown_exact : rdn (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK) = q11EdgeEndpointPi082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpointPi082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeEndpointPi082P02LogK]
  have hBridge9 : pow2z q11EdgeEndpointPi082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpointPi082P02LogArgument = N3.frac (10569001) (25000000) := by simp only [q11EdgeEndpointPi082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (10569001 : Int) * 2 * (12500000 : Int) = (10569001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK) = N3.frac (10569001) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (12500000 : Nat) := by decide +kernel
  have hInt18 : (929659159478 : Int) * 12500000 ≤ (10569001 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (10569001 : Int) * 1099511627776 < ((929659159478 : Int)+1) * 12500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK)) = N3.frac (929659159478) 1099511627776 := root129_rdn_cert (929659159478 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpointPi082P02LogDown = N3.frac (464829579739) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (929659159478 : Int) * 549755813888 = (464829579739 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK)) = q11EdgeEndpointPi082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpointPi082P02LogUp_exact : rup (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK) = q11EdgeEndpointPi082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeEndpointPi082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeEndpointPi082P02LogK]
  have hBridge16 : pow2z q11EdgeEndpointPi082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpointPi082P02LogArgument = N3.frac (10569001) (25000000) := by simp only [q11EdgeEndpointPi082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10569001 : Int) * 2 * (12500000 : Int) = (10569001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK) = N3.frac (10569001) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (12500000 : Nat) := by decide +kernel
  have hInt25 : ((929659159479 : Int)-1) * 12500000 < (10569001 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (10569001 : Int) * 1099511627776 ≤ (929659159479 : Int) * 12500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK)) = N3.frac (929659159479) 1099511627776 := root129_rup_cert (929659159479 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpointPi082P02LogUp = N3.frac (929659159479) (1099511627776) := by simp only [q11EdgeEndpointPi082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (929659159479 : Int) * 1099511627776 = (929659159479 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpointPi082P02LogArgument / pow2z q11EdgeEndpointPi082P02LogK)) = q11EdgeEndpointPi082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpointPi082P02LogY_exact : logCoordinate q11EdgeEndpointPi082P02LogDown = q11EdgeEndpointPi082P02LogY := by
  have hBridge1 : q11EdgeEndpointPi082P02LogDown = N3.frac (464829579739) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((464829579739 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-84926234149 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P02LogDown - (1 : Rat)) = N3.frac (-84926234149) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((464829579739 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1014585393627 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P02LogDown + (1 : Rat)) = N3.frac (1014585393627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-84926234149 : Int) * 549755813888 * (1014585393627 : Int) = (-84926234149 : Int) * 549755813888 * (1014585393627 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P02LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P02LogDown + (1 : Rat))) = N3.frac (-84926234149) (1014585393627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P02LogDown = ((q11EdgeEndpointPi082P02LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P02LogDown = N3.frac (-84926234149) (1014585393627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-84926234149 : Int) * 1014585393627 = (-84926234149 : Int) * 1014585393627 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P02LogDown = q11EdgeEndpointPi082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P02LogH0 : Rat := ((446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988 : Rat) / 444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865)
def q11EdgeEndpointPi082P02LogH1 : Rat := ((144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523 : Rat) / 432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185)
def q11EdgeEndpointPi082P02LogH2 : Rat := ((84411634108655548853514397765770910579033111041096219376439223782541938528 : Rat) / 419944950914907211583460676628826535431136460783394853523598892400937800265)
def q11EdgeEndpointPi082P02LogH3 : Rat := ((11719818708746783394636614503270652273231886506695 : Rat) / 81591543358447395265233475869426058688616309471357)
def q11EdgeEndpointPi082P02LogH4 : Rat := ((1265347879754930757572692 : Rat) / 11323218730573799854366419)
def q11EdgeEndpointPi082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P02LogP1 : Rat := ((7212465246730773754201 : Rat) / 1029383520961254532215129)
def q11EdgeEndpointPi082P02LogP2 : Rat := ((52019654935299201126261348276721023565148401 : Rat) / 1059630433226589548899136050252286476475536486641)
def q11EdgeEndpointPi082P02LogP3 : Rat := ((375189953367772465264033207321186546192839243250018532302462182601 : Rat) / 1090766106272486263853144614620328663457497300736090528632724395846591689)
def q11EdgeEndpointPi082P02LogP4 : Rat := ((2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801 : Rat) / 1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881)
def q11EdgeEndpointPi082P02LogP5 : Rat := ((19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001 : Rat) / 1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649)
def q11EdgeEndpointPi082P02LogP6 : Rat := ((140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201 : Rat) / 1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721)
theorem q11EdgeEndpointPi082P02LogH6_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 6 0 = q11EdgeEndpointPi082P02LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P02LogH5_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 5 1 = q11EdgeEndpointPi082P02LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7212465246730773754201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1029383520961254532215129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH6)) = q11EdgeEndpointPi082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 5 0 q11EdgeEndpointPi082P02LogH6 q11EdgeEndpointPi082P02LogH5 q11EdgeEndpointPi082P02LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P02LogH4_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 4 2 = q11EdgeEndpointPi082P02LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH4 = N3.frac (1265347879754930757572692) (11323218730573799854366419) := by simp only [q11EdgeEndpointPi082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11323218730573799854366419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7212465246730773754201 : Int) * (1 : Int) * (11323218730573799854366419 : Int) = (7212465246730773754201 : Int) * 1029383520961254532215129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH5) = N3.frac (7212465246730773754201) (11323218730573799854366419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11323218730573799854366419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11323218730573799854366419 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11323218730573799854366419 + (7212465246730773754201 : Int) * 9) * (11323218730573799854366419 : Int) = (1265347879754930757572692 : Int) * 9 * 11323218730573799854366419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH5)) = N3.frac (1265347879754930757572692) (11323218730573799854366419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11323218730573799854366419 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11323218730573799854366419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1265347879754930757572692 : Int) * 11323218730573799854366419 = (1265347879754930757572692 : Int) * 11323218730573799854366419 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH5)) = q11EdgeEndpointPi082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 4 1 q11EdgeEndpointPi082P02LogH5 q11EdgeEndpointPi082P02LogH4 q11EdgeEndpointPi082P02LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P02LogH3_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 3 3 = q11EdgeEndpointPi082P02LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH3 = N3.frac (11719818708746783394636614503270652273231886506695) (81591543358447395265233475869426058688616309471357) := by simp only [q11EdgeEndpointPi082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P02LogH4 = N3.frac (1265347879754930757572692) (11323218730573799854366419) := by simp only [q11EdgeEndpointPi082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11323218730573799854366419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11655934765492485037890496552775151241230901353051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7212465246730773754201 : Int) * (1265347879754930757572692 : Int) * (11655934765492485037890496552775151241230901353051 : Int) = (9126277607756908106588278642214433142997879092 : Int) * 1029383520961254532215129 * 11323218730573799854366419 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH4) = N3.frac (9126277607756908106588278642214433142997879092) (11655934765492485037890496552775151241230901353051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11655934765492485037890496552775151241230901353051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81591543358447395265233475869426058688616309471357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11655934765492485037890496552775151241230901353051 + (9126277607756908106588278642214433142997879092 : Int) * 7) * (81591543358447395265233475869426058688616309471357 : Int) = (11719818708746783394636614503270652273231886506695 : Int) * 7 * 11655934765492485037890496552775151241230901353051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH4)) = N3.frac (11719818708746783394636614503270652273231886506695) (81591543358447395265233475869426058688616309471357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81591543358447395265233475869426058688616309471357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81591543358447395265233475869426058688616309471357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11719818708746783394636614503270652273231886506695 : Int) * 81591543358447395265233475869426058688616309471357 = (11719818708746783394636614503270652273231886506695 : Int) * 81591543358447395265233475869426058688616309471357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH4)) = q11EdgeEndpointPi082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 3 2 q11EdgeEndpointPi082P02LogH4 q11EdgeEndpointPi082P02LogH3 q11EdgeEndpointPi082P02LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P02LogH2_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 2 4 = q11EdgeEndpointPi082P02LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH2 = N3.frac (84411634108655548853514397765770910579033111041096219376439223782541938528) (419944950914907211583460676628826535431136460783394853523598892400937800265) := by simp only [q11EdgeEndpointPi082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P02LogH3 = N3.frac (11719818708746783394636614503270652273231886506695) (81591543358447395265233475869426058688616309471357) := by simp only [q11EdgeEndpointPi082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81591543358447395265233475869426058688616309471357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (83988990182981442316692135325765307086227292156678970704719778480187560053 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7212465246730773754201 : Int) * (11719818708746783394636614503270652273231886506695 : Int) * (83988990182981442316692135325765307086227292156678970704719778480187560053 : Int) = (84528785134821307364452488001120698561163776883449734343889060470875695 : Int) * 1029383520961254532215129 * 81591543358447395265233475869426058688616309471357 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH3) = N3.frac (84528785134821307364452488001120698561163776883449734343889060470875695) (83988990182981442316692135325765307086227292156678970704719778480187560053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83988990182981442316692135325765307086227292156678970704719778480187560053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (419944950914907211583460676628826535431136460783394853523598892400937800265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 83988990182981442316692135325765307086227292156678970704719778480187560053 + (84528785134821307364452488001120698561163776883449734343889060470875695 : Int) * 5) * (419944950914907211583460676628826535431136460783394853523598892400937800265 : Int) = (84411634108655548853514397765770910579033111041096219376439223782541938528 : Int) * 5 * 83988990182981442316692135325765307086227292156678970704719778480187560053 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH3)) = N3.frac (84411634108655548853514397765770910579033111041096219376439223782541938528) (419944950914907211583460676628826535431136460783394853523598892400937800265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419944950914907211583460676628826535431136460783394853523598892400937800265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (419944950914907211583460676628826535431136460783394853523598892400937800265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84411634108655548853514397765770910579033111041096219376439223782541938528 : Int) * 419944950914907211583460676628826535431136460783394853523598892400937800265 = (84411634108655548853514397765770910579033111041096219376439223782541938528 : Int) * 419944950914907211583460676628826535431136460783394853523598892400937800265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH3)) = q11EdgeEndpointPi082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 2 3 q11EdgeEndpointPi082P02LogH3 q11EdgeEndpointPi082P02LogH2 q11EdgeEndpointPi082P02LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P02LogH1_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 1 5 = q11EdgeEndpointPi082P02LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH1 = N3.frac (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523) (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185) := by simp only [q11EdgeEndpointPi082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P02LogH2 = N3.frac (84411634108655548853514397765770910579033111041096219376439223782541938528) (419944950914907211583460676628826535431136460783394853523598892400937800265) := by simp only [q11EdgeEndpointPi082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (419944950914907211583460676628826535431136460783394853523598892400937800265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7212465246730773754201 : Int) * (84411634108655548853514397765770910579033111041096219376439223782541938528 : Int) * (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) = (608815977428432140646851136630695618816948064645923653266746080590988763981746933948834723756128 : Int) * 1029383520961254532215129 * 419944950914907211583460676628826535431136460783394853523598892400937800265 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH2) = N3.frac (608815977428432140646851136630695618816948064645923653266746080590988763981746933948834723756128) (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 + (608815977428432140646851136630695618816948064645923653266746080590988763981746933948834723756128 : Int) * 3) * (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) = (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523 : Int) * 3 * 432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH2)) = N3.frac (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523) (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523 : Int) * 432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 = (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523 : Int) * 432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH2)) = q11EdgeEndpointPi082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 1 4 q11EdgeEndpointPi082P02LogH2 q11EdgeEndpointPi082P02LogH1 q11EdgeEndpointPi082P02LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P02LogH0_exact : hsum (q11EdgeEndpointPi082P02LogY ^ 2) 0 6 = q11EdgeEndpointPi082P02LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge8 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P02LogH0 = N3.frac (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988) (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865) := by simp only [q11EdgeEndpointPi082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P02LogH1 = N3.frac (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523) (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185) := by simp only [q11EdgeEndpointPi082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7212465246730773754201 : Int) * (144703620038324563234307506446370941513981037574337347803016799378819375381349333760003301061492523 : Int) * (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) = (1043669830602550708057453737694219893780176358010335188066396865742745179364941146039784842420137494481215397389001339123 : Int) * 1029383520961254532215129 * 432284412182688393280981965929220737685492268529074272449250159894685159852102760478163399013209185 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH1) = N3.frac (1043669830602550708057453737694219893780176358010335188066396865742745179364941146039784842420137494481215397389001339123) (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 + (1043669830602550708057453737694219893780176358010335188066396865742745179364941146039784842420137494481215397389001339123 : Int) * 1) * (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) = (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988 : Int) * 1 * 444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH1)) = N3.frac (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988) (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988 : Int) * 444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 = (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988 : Int) * 444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P02LogY ^ 2) * q11EdgeEndpointPi082P02LogH1)) = q11EdgeEndpointPi082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 0 5 q11EdgeEndpointPi082P02LogH1 q11EdgeEndpointPi082P02LogH0 q11EdgeEndpointPi082P02LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P02LogP0_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P02LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P02LogP1_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P02LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP1 = N3.frac (7212465246730773754201) (1029383520961254532215129) := by simp only [q11EdgeEndpointPi082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge10 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7212465246730773754201 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1 * 1029383520961254532215129 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02LogP0 * (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7212465246730773754201 : Int) * 1029383520961254532215129 = (7212465246730773754201 : Int) * 1029383520961254532215129 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02LogP0 * (q11EdgeEndpointPi082P02LogY ^ 2)) = q11EdgeEndpointPi082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 0 q11EdgeEndpointPi082P02LogP0 q11EdgeEndpointPi082P02LogP1 q11EdgeEndpointPi082P02LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P02LogP2_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P02LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP2 = N3.frac (52019654935299201126261348276721023565148401) (1059630433226589548899136050252286476475536486641) := by simp only [q11EdgeEndpointPi082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02LogP1 = N3.frac (7212465246730773754201) (1029383520961254532215129) := by simp only [q11EdgeEndpointPi082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge10 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge9.trans hBridge8
  have hInt11 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1059630433226589548899136050252286476475536486641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7212465246730773754201 : Int) * (7212465246730773754201 : Int) * (1059630433226589548899136050252286476475536486641 : Int) = (52019654935299201126261348276721023565148401 : Int) * 1029383520961254532215129 * 1029383520961254532215129 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02LogP1 * (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (52019654935299201126261348276721023565148401) (1059630433226589548899136050252286476475536486641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059630433226589548899136050252286476475536486641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1059630433226589548899136050252286476475536486641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52019654935299201126261348276721023565148401 : Int) * 1059630433226589548899136050252286476475536486641 = (52019654935299201126261348276721023565148401 : Int) * 1059630433226589548899136050252286476475536486641 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02LogP1 * (q11EdgeEndpointPi082P02LogY ^ 2)) = q11EdgeEndpointPi082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 1 q11EdgeEndpointPi082P02LogP1 q11EdgeEndpointPi082P02LogP2 q11EdgeEndpointPi082P02LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P02LogP3_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P02LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP3 = N3.frac (375189953367772465264033207321186546192839243250018532302462182601) (1090766106272486263853144614620328663457497300736090528632724395846591689) := by simp only [q11EdgeEndpointPi082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02LogP2 = N3.frac (52019654935299201126261348276721023565148401) (1059630433226589548899136050252286476475536486641) := by simp only [q11EdgeEndpointPi082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge10 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge9.trans hBridge8
  have hInt11 : (1059630433226589548899136050252286476475536486641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1090766106272486263853144614620328663457497300736090528632724395846591689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52019654935299201126261348276721023565148401 : Int) * (7212465246730773754201 : Int) * (1090766106272486263853144614620328663457497300736090528632724395846591689 : Int) = (375189953367772465264033207321186546192839243250018532302462182601 : Int) * 1059630433226589548899136050252286476475536486641 * 1029383520961254532215129 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02LogP2 * (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (375189953367772465264033207321186546192839243250018532302462182601) (1090766106272486263853144614620328663457497300736090528632724395846591689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1090766106272486263853144614620328663457497300736090528632724395846591689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1090766106272486263853144614620328663457497300736090528632724395846591689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (375189953367772465264033207321186546192839243250018532302462182601 : Int) * 1090766106272486263853144614620328663457497300736090528632724395846591689 = (375189953367772465264033207321186546192839243250018532302462182601 : Int) * 1090766106272486263853144614620328663457497300736090528632724395846591689 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02LogP2 * (q11EdgeEndpointPi082P02LogY ^ 2)) = q11EdgeEndpointPi082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 2 q11EdgeEndpointPi082P02LogP2 q11EdgeEndpointPi082P02LogP3 q11EdgeEndpointPi082P02LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P02LogP4_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P02LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP4 = N3.frac (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801) (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881) := by simp only [q11EdgeEndpointPi082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02LogP3 = N3.frac (375189953367772465264033207321186546192839243250018532302462182601) (1090766106272486263853144614620328663457497300736090528632724395846591689) := by simp only [q11EdgeEndpointPi082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge10 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge9.trans hBridge8
  have hInt11 : (1090766106272486263853144614620328663457497300736090528632724395846591689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (375189953367772465264033207321186546192839243250018532302462182601 : Int) * (7212465246730773754201 : Int) * (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 : Int) = (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801 : Int) * 1090766106272486263853144614620328663457497300736090528632724395846591689 * 1029383520961254532215129 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02LogP3 * (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801) (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801 : Int) * 1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 = (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801 : Int) * 1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02LogP3 * (q11EdgeEndpointPi082P02LogY ^ 2)) = q11EdgeEndpointPi082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 3 q11EdgeEndpointPi082P02LogP3 q11EdgeEndpointPi082P02LogP4 q11EdgeEndpointPi082P02LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P02LogP5_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P02LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP5 = N3.frac (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001) (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649) := by simp only [q11EdgeEndpointPi082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02LogP4 = N3.frac (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801) (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881) := by simp only [q11EdgeEndpointPi082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge10 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge9.trans hBridge8
  have hInt11 : (1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2706044499587598532913646929279725137511461106772892790580532743552512662461161152856801 : Int) * (7212465246730773754201 : Int) * (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 : Int) = (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001 : Int) * 1122816655019969852677875236179794123858421476698894214153896519206974441174292884358865971462881 * 1029383520961254532215129 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02LogP4 * (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001) (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001 : Int) * 1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 = (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001 : Int) * 1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02LogP4 * (q11EdgeEndpointPi082P02LogY ^ 2)) = q11EdgeEndpointPi082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 4 q11EdgeEndpointPi082P02LogP4 q11EdgeEndpointPi082P02LogP5 q11EdgeEndpointPi082P02LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P02LogP6_exact : (q11EdgeEndpointPi082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P02LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P02LogP6 = N3.frac (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201) (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721) := by simp only [q11EdgeEndpointPi082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02LogP5 = N3.frac (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001) (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649) := by simp only [q11EdgeEndpointPi082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge10 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge9.trans hBridge8
  have hInt11 : (1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19517251909382522049238861372703942996189944446892825870607273949510951357208529695718303487264871682925171001 : Int) * (7212465246730773754201 : Int) * (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 : Int) = (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201 : Int) * 1155808961738394835728009632307358829437833971397905607187854637261790946749469374679716038453376276489635508601530126649 * 1029383520961254532215129 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02LogP5 * (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201) (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201 : Int) * 1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 = (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201 : Int) * 1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02LogP5 * (q11EdgeEndpointPi082P02LogY ^ 2)) = q11EdgeEndpointPi082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02LogY ^ 2) 5 q11EdgeEndpointPi082P02LogP5 q11EdgeEndpointPi082P02LogP6 q11EdgeEndpointPi082P02LogP5_exact hBridge19
def q11EdgeEndpointPi082P02LogPositive : QI := ⟨((-946625132117 : Rat) / 1099511627776), ((-473312566057 : Rat) / 549755813888)⟩
theorem q11EdgeEndpointPi082P02LogPositive_exact : logPos q11EdgeEndpointPi082P02LogArgument q11EdgeEndpointPi082P02LogK = q11EdgeEndpointPi082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P02LogArgument q11EdgeEndpointPi082P02LogK q11EdgeEndpointPi082P02LogDown q11EdgeEndpointPi082P02LogUp q11EdgeEndpointPi082P02LogY q11EdgeEndpointPi082P02LogH0 q11EdgeEndpointPi082P02LogP6 q11EdgeEndpointPi082P02LogPositive
    q11EdgeEndpointPi082P02LogDown_exact q11EdgeEndpointPi082P02LogUp_exact q11EdgeEndpointPi082P02LogY_exact q11EdgeEndpointPi082P02LogH0_exact q11EdgeEndpointPi082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02LogDown = N3.frac (464829579739) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P02LogUp = N3.frac (929659159479) (1099511627776) := by simp only [q11EdgeEndpointPi082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P02LogY = N3.frac (-84926234149) (1014585393627) := by simp only [q11EdgeEndpointPi082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P02LogH0 = N3.frac (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988) (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865) := by simp only [q11EdgeEndpointPi082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P02LogP6 = N3.frac (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201) (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721) := by simp only [q11EdgeEndpointPi082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (464829579739 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1014585393627 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-84926234149 : Int) * 1 < (0 : Int) * 1014585393627 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082P02LogY) = N3.frac (84926234149) (1014585393627) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-84926234149) (1014585393627))
  have hInt18 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-84926234149 : Int) * (446030120099884562463341162176027369227346255346203993955390432211532259677910650397730459646970003942990886208978100098988 : Int) * (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) = (-37879658417109387619632127767831082713634085295430063448974468506710900583473311218778536994167970433241897249556689075019814965941212 : Int) * 1014585393627 * 444986450269282011755283708438333149333566078988193658767324035345789514498545709251690674804549866448509670811589098759865 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0) = N3.frac (-37879658417109387619632127767831082713634085295430063448974468506710900583473311218778536994167970433241897249556689075019814965941212) (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-37879658417109387619632127767831082713634085295430063448974468506710900583473311218778536994167970433241897249556689075019814965941212 : Int) * (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) = (-75759316834218775239264255535662165427268170590860126897948937013421801166946622437557073988335940866483794499113378150039629931882424 : Int) * 1 * 451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) = N3.frac (-75759316834218775239264255535662165427268170590860126897948937013421801166946622437557073988335940866483794499113378150039629931882424) (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1207123972557688156040352069063857563458363681264504390279586388806762592985993004852764742137591324074168207617759869583457557336331374947273094270952549067 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84926234149 : Int) * (140767501108111277049470089496934984407098549427726425221226159106606349204045638456397592337337947444486547936319295367760667125201 : Int) * (1207123972557688156040352069063857563458363681264504390279586388806762592985993004852764742137591324074168207617759869583457557336331374947273094270952549067 : Int) = (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * 1014585393627 * 1189770698592840797997414978277218674760230430589138109442698032403262607062929941298994897852941514919261091474616927812278038185823797883872721 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) = N3.frac (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949) (1207123972557688156040352069063857563458363681264504390279586388806762592985993004852764742137591324074168207617759869583457557336331374947273094270952549067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1014585393627 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-84926234149 : Int) * (-84926234149 : Int) * (1029383520961254532215129 : Int) = (7212465246730773754201 : Int) * 1014585393627 * 1014585393627 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) = N3.frac (7212465246730773754201) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082P02LogY ^ 2) = (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogY) := pow_two q11EdgeEndpointPi082P02LogY
  have hBridge39 : (q11EdgeEndpointPi082P02LogY ^ 2) = N3.frac (7212465246730773754201) (1029383520961254532215129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1029383520961254532215129 - (7212465246730773754201 : Int) * 1) * (1029383520961254532215129 : Int) = (1022171055714523758460928 : Int) * 1 * 1029383520961254532215129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2)) = N3.frac (1022171055714523758460928) (1029383520961254532215129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1207123972557688156040352069063857563458363681264504390279586388806762592985993004852764742137591324074168207617759869583457557336331374947273094270952549067 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1029383520961254532215129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1198666153364664936627621237392228972592667899613278037152477897327727068075648479146104915241303980927502645924058419871890152698181537365544485772846956544 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1022171055714523758460928 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * 1029383520961254532215129 * (1198666153364664936627621237392228972592667899613278037152477897327727068075648479146104915241303980927502645924058419871890152698181537365544485772846956544 : Int) = (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * 1207123972557688156040352069063857563458363681264504390279586388806762592985993004852764742137591324074168207617759869583457557336331374947273094270952549067 * (1022171055714523758460928 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))) = N3.frac (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949) (1198666153364664936627621237392228972592667899613278037152477897327727068075648479146104915241303980927502645924058419871890152698181537365544485772846956544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1198666153364664936627621237392228972592667899613278037152477897327727068075648479146104915241303980927502645924058419871890152698181537365544485772846956544 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * (599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 : Int) = (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * 1 * 1198666153364664936627621237392228972592667899613278037152477897327727068075648479146104915241303980927502645924058419871890152698181537365544485772846956544 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2)))) = N3.frac (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949) (599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeEndpointPi082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeEndpointPi082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeEndpointPi082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeEndpointPi082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((929659159479 : Int) * 549755813888 - (464829579739 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082P02LogUp - q11EdgeEndpointPi082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (929659159478 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (464829579739 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (929659159478 : Int) = (1 : Int) * 1099511627776 * (464829579739 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P02LogUp - q11EdgeEndpointPi082P02LogDown) / q11EdgeEndpointPi082P02LogDown) = N3.frac (1) (929659159478) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (32963319217528285757259584028286296746298367239365146021693142176512494372080333176517885169135859475506322762911606546476979199199992277552473358753291304960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-75759316834218775239264255535662165427268170590860126897948937013421801166946622437557073988335940866483794499113378150039629931882424 : Int) * 599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 - (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * 451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355) * (32963319217528285757259584028286296746298367239365146021693142176512494372080333176517885169135859475506322762911606546476979199199992277552473358753291304960 : Int) = (-5531355776332407330524273251465754818315267230295017907425243235418846835167460839323615431834628233749785290535558168752117193516406092901277996523364601443 : Int) * 451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 * 599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) = N3.frac (-5531355776332407330524273251465754818315267230295017907425243235418846835167460839323615431834628233749785290535558168752117193516406092901277996523364601443) (32963319217528285757259584028286296746298367239365146021693142176512494372080333176517885169135859475506322762911606546476979199199992277552473358753291304960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (32963319217528285757259584028286296746298367239365146021693142176512494372080333176517885169135859475506322762911606546476979199199992277552473358753291304960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3143627092125729156232794192150716471319042896210207559747041909838914334495576207782543675340257594633705402651940016410539550704955318217513404727296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5531355776332407330524273251465754818315267230295017907425243235418846835167460839323615431834628233749785290535558168752117193516406092901277996523364601443 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 32963319217528285757259584028286296746298367239365146021693142176512494372080333176517885169135859475506322762911606546476979199199992277552473358753291304960) * (3143627092125729156232794192150716471319042896210207559747041909838914334495576207782543675340257594633705402651940016410539550704955318217513404727296000000000000000000000 : Int) = (-2706507449518165698252305990806701837455739709545207953705270263615537908574749865284436753965645817653278740263872330418213886509996939813474821194235517100606673362895603 : Int) * 32963319217528285757259584028286296746298367239365146021693142176512494372080333176517885169135859475506322762911606546476979199199992277552473358753291304960 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogK : Rat) * L2.hi)) = N3.frac (-2706507449518165698252305990806701837455739709545207953705270263615537908574749865284436753965645817653278740263872330418213886509996939813474821194235517100606673362895603) (3143627092125729156232794192150716471319042896210207559747041909838914334495576207782543675340257594633705402651940016410539550704955318217513404727296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-75759316834218775239264255535662165427268170590860126897948937013421801166946622437557073988335940866483794499113378150039629931882424 : Int) * 599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 + (11954853759677075277850706676988686103586915346417344341052591913171579465272839669630220853880610720013520749120565219629133482067266824688949 : Int) * 451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355) * (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 : Int) = (-1843785258777030765536902924395063746860266158274541115579045775847110350019003988527478473156989636485286141118785560489904643780748962739416865724216272351 : Int) * 451476752805140950043404962522966539772358712973851437166150776006765915624596221940178478911819477541211464887892318318659808574380355 * 599333076682332468313810618696114486296333949806639018576238948663863534037824239573052457620651990463751322962029209935945076349090768682772242886423478272 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) = N3.frac (-1843785258777030765536902924395063746860266158274541115579045775847110350019003988527478473156989636485286141118785560489904643780748962739416865724216272351) (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (929659159478 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1843785258777030765536902924395063746860266158274541115579045775847110350019003988527478473156989636485286141118785560489904643780748962739416865724216272351 : Int) * 929659159478 + (1 : Int) * 10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320) * (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 : Int) = (-1843785258765211624123098083915936620950809415038124725745882543385144839916731494311340500211080460193755228668376053540335121107692867748931020340963730911 : Int) * 10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 * 929659159478 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogUp - q11EdgeEndpointPi082P02LogDown) / q11EdgeEndpointPi082P02LogDown)) = N3.frac (-1843785258765211624123098083915936620950809415038124725745882543385144839916731494311340500211080460193755228668376053540335121107692867748931020340963730911) (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1047875697375243052077598064050238823773014298736735853249013969946304778165192069260847891780085864877901800883980005470179850234985106072504468242432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1843785258765211624123098083915936620950809415038124725745882543385144839916731494311340500211080460193755228668376053540335121107692867748931020340963730911 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320) * (1047875697375243052077598064050238823773014298736735853249013969946304778165192069260847891780085864877901800883980005470179850234985106072504468242432000000000000000000000 : Int) = (-902169149838219601119936553548997517201099352758783649626117730042345851859340974452935190572399873815250606340082043323500070243035202516478850885581767234970886164441519 : Int) * 10987773072509428585753194676095432248766122413121715340564380725504164790693444392172628389711953158502107587637202182158993066399997425850824452917763768320 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogUp - q11EdgeEndpointPi082P02LogDown) / q11EdgeEndpointPi082P02LogDown)) + ((q11EdgeEndpointPi082P02LogK : Rat) * L2.lo)) = N3.frac (-902169149838219601119936553548997517201099352758783649626117730042345851859340974452935190572399873815250606340082043323500070243035202516478850885581767234970886164441519) (1047875697375243052077598064050238823773014298736735853249013969946304778165192069260847891780085864877901800883980005470179850234985106072504468242432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3143627092125729156232794192150716471319042896210207559747041909838914334495576207782543675340257594633705402651940016410539550704955318217513404727296000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-946625132117 : Int) * 3143627092125729156232794192150716471319042896210207559747041909838914334495576207782543675340257594633705402651940016410539550704955318217513404727296000000000000000000000 ≤ (-2706507449518165698252305990806701837455739709545207953705270263615537908574749865284436753965645817653278740263872330418213886509996939813474821194235517100606673362895603 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-2706507449518165698252305990806701837455739709545207953705270263615537908574749865284436753965645817653278740263872330418213886509996939813474821194235517100606673362895603 : Int) * 1099511627776 < ((-946625132117 : Int)+1) * 3143627092125729156232794192150716471319042896210207559747041909838914334495576207782543675340257594633705402651940016410539550704955318217513404727296000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogK : Rat) * L2.hi))) = N3.frac (-946625132117) 1099511627776 := root129_rdn_cert (-946625132117 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1047875697375243052077598064050238823773014298736735853249013969946304778165192069260847891780085864877901800883980005470179850234985106072504468242432000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-946625132114 : Int)-1) * 1047875697375243052077598064050238823773014298736735853249013969946304778165192069260847891780085864877901800883980005470179850234985106072504468242432000000000000000000000 < (-902169149838219601119936553548997517201099352758783649626117730042345851859340974452935190572399873815250606340082043323500070243035202516478850885581767234970886164441519 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-902169149838219601119936553548997517201099352758783649626117730042345851859340974452935190572399873815250606340082043323500070243035202516478850885581767234970886164441519 : Int) * 1099511627776 ≤ (-946625132114 : Int) * 1047875697375243052077598064050238823773014298736735853249013969946304778165192069260847891780085864877901800883980005470179850234985106072504468242432000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogUp - q11EdgeEndpointPi082P02LogDown) / q11EdgeEndpointPi082P02LogDown)) + ((q11EdgeEndpointPi082P02LogK : Rat) * L2.lo))) = N3.frac (-946625132114) 1099511627776 := root129_rup_cert (-946625132114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082P02LogPositive.lo = N3.frac (-946625132117) (1099511627776) := by simp only [q11EdgeEndpointPi082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082P02LogPositive.hi = N3.frac (-473312566057) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-946625132117 : Int) * 1099511627776 = (-946625132117 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-946625132114 : Int) * 549755813888 = (-473312566057 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P02LogY * q11EdgeEndpointPi082P02LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P02LogY) * q11EdgeEndpointPi082P02LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P02LogY ^ 2))))) + ((q11EdgeEndpointPi082P02LogUp - q11EdgeEndpointPi082P02LogDown) / q11EdgeEndpointPi082P02LogDown)) + ((q11EdgeEndpointPi082P02LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082P02LogValue : QI := ⟨((-946625132117 : Rat) / 1099511627776), ((-473312566057 : Rat) / 549755813888)⟩
theorem q11EdgeEndpointPi082P02LogValue_exact : logI q11EdgeEndpointPi082P02LogArgument = q11EdgeEndpointPi082P02LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P02LogArgument q11EdgeEndpointPi082P02LogK q11EdgeEndpointPi082P02LogPositive q11EdgeEndpointPi082P02LogValue q11EdgeEndpointPi082P02LogK_exact q11EdgeEndpointPi082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02LogArgument = N3.frac (10569001) (25000000) := by simp only [q11EdgeEndpointPi082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (10569001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P02LogPositive.lo = N3.frac (-946625132117) (1099511627776) := by simp only [q11EdgeEndpointPi082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P02LogPositive.hi = N3.frac (-473312566057) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P02LogValue.lo = N3.frac (-946625132117) (1099511627776) := by simp only [q11EdgeEndpointPi082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P02LogValue.hi = N3.frac (-473312566057) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-946625132117 : Int) * 1099511627776 = (-946625132117 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P02LogPositive.lo = q11EdgeEndpointPi082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-473312566057 : Int) * 549755813888 = (-473312566057 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P02LogPositive.hi = q11EdgeEndpointPi082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P02AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P02AtanArgument = q11EdgeEndpointPi082P02AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P02AtanArgument = q11EdgeEndpointPi082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P02AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P02AtanMagnitude = q11EdgeEndpointPi082P02AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P02AtanMagnitude = q11EdgeEndpointPi082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P02AtanIndex_exact : atIdx q11EdgeEndpointPi082P02AtanReduced = q11EdgeEndpointPi082P02AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P02AtanIndex]
theorem q11EdgeEndpointPi082P02AtanRatio_exact : (q11EdgeEndpointPi082P02AtanReduced - (q11EdgeEndpointPi082P02AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P02AtanReduced * ((q11EdgeEndpointPi082P02AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P02AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P02AtanReduced - ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P02AtanReduced * ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P02AtanReduced * ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P02AtanReduced - ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P02AtanReduced * ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P02AtanReduced - ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P02AtanReduced * ((q11EdgeEndpointPi082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P02AtanDown_exact : rdn q11EdgeEndpointPi082P02AtanRatio = q11EdgeEndpointPi082P02AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P02AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P02AtanRatio) = q11EdgeEndpointPi082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P02AtanUp_exact : rup q11EdgeEndpointPi082P02AtanRatio = q11EdgeEndpointPi082P02AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P02AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P02AtanRatio) = q11EdgeEndpointPi082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P02AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P02AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P02AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P02AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P02AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P02AtanH6_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P02AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P02AtanH5_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P02AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH6)) = q11EdgeEndpointPi082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P02AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P02AtanH6 q11EdgeEndpointPi082P02AtanH5 q11EdgeEndpointPi082P02AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P02AtanH4_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P02AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH5)) = q11EdgeEndpointPi082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P02AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P02AtanH5 q11EdgeEndpointPi082P02AtanH4 q11EdgeEndpointPi082P02AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P02AtanH3_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P02AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P02AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH4)) = q11EdgeEndpointPi082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P02AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P02AtanH4 q11EdgeEndpointPi082P02AtanH3 q11EdgeEndpointPi082P02AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P02AtanH2_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P02AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P02AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH3)) = q11EdgeEndpointPi082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P02AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P02AtanH3 q11EdgeEndpointPi082P02AtanH2 q11EdgeEndpointPi082P02AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P02AtanH1_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P02AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P02AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH2)) = q11EdgeEndpointPi082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P02AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P02AtanH2 q11EdgeEndpointPi082P02AtanH1 q11EdgeEndpointPi082P02AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P02AtanH0_exact : hsum (-q11EdgeEndpointPi082P02AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P02AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P02AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P02AtanDown ^ 2)) * q11EdgeEndpointPi082P02AtanH1)) = q11EdgeEndpointPi082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P02AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P02AtanH1 q11EdgeEndpointPi082P02AtanH0 q11EdgeEndpointPi082P02AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P02AtanP0_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P02AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P02AtanP1_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P02AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02AtanP0 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02AtanP0 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = q11EdgeEndpointPi082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02AtanDown ^ 2) 0 q11EdgeEndpointPi082P02AtanP0 q11EdgeEndpointPi082P02AtanP1 q11EdgeEndpointPi082P02AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P02AtanP2_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P02AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02AtanP1 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02AtanP1 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = q11EdgeEndpointPi082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02AtanDown ^ 2) 1 q11EdgeEndpointPi082P02AtanP1 q11EdgeEndpointPi082P02AtanP2 q11EdgeEndpointPi082P02AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P02AtanP3_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P02AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02AtanP2 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02AtanP2 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = q11EdgeEndpointPi082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02AtanDown ^ 2) 2 q11EdgeEndpointPi082P02AtanP2 q11EdgeEndpointPi082P02AtanP3 q11EdgeEndpointPi082P02AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P02AtanP4_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P02AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02AtanP3 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02AtanP3 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = q11EdgeEndpointPi082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02AtanDown ^ 2) 3 q11EdgeEndpointPi082P02AtanP3 q11EdgeEndpointPi082P02AtanP4 q11EdgeEndpointPi082P02AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P02AtanP5_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P02AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02AtanP4 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02AtanP4 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = q11EdgeEndpointPi082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02AtanDown ^ 2) 4 q11EdgeEndpointPi082P02AtanP4 q11EdgeEndpointPi082P02AtanP5 q11EdgeEndpointPi082P02AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P02AtanP6_exact : (q11EdgeEndpointPi082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P02AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P02AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanDown) := pow_two q11EdgeEndpointPi082P02AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P02AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P02AtanP5 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P02AtanP5 * (q11EdgeEndpointPi082P02AtanDown ^ 2)) = q11EdgeEndpointPi082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P02AtanDown ^ 2) 5 q11EdgeEndpointPi082P02AtanP5 q11EdgeEndpointPi082P02AtanP6 q11EdgeEndpointPi082P02AtanP5_exact hBridge19
def q11EdgeEndpointPi082P02AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P02AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P02AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P02AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P02AtanSeries_exact : atser q11EdgeEndpointPi082P02AtanRatio = q11EdgeEndpointPi082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P02AtanRatio q11EdgeEndpointPi082P02AtanDown q11EdgeEndpointPi082P02AtanUp q11EdgeEndpointPi082P02AtanH0 q11EdgeEndpointPi082P02AtanP6 q11EdgeEndpointPi082P02AtanSeries
    q11EdgeEndpointPi082P02AtanDown_exact q11EdgeEndpointPi082P02AtanUp_exact q11EdgeEndpointPi082P02AtanH0_exact q11EdgeEndpointPi082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P02AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P02AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P02AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanH0) - ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanH0) + ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P02AtanUp - q11EdgeEndpointPi082P02AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanH0) + ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P02AtanUp - q11EdgeEndpointPi082P02AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanH0) - ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanH0) + ((q11EdgeEndpointPi082P02AtanDown * q11EdgeEndpointPi082P02AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P02AtanUp - q11EdgeEndpointPi082P02AtanDown)) = q11EdgeEndpointPi082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P02AtanShifted_exact : atanS q11EdgeEndpointPi082P02AtanReduced = q11EdgeEndpointPi082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P02AtanReduced q11EdgeEndpointPi082P02AtanRatio q11EdgeEndpointPi082P02AtanIndex q11EdgeEndpointPi082P02AtanSeries q11EdgeEndpointPi082P02AtanShifted
    q11EdgeEndpointPi082P02AtanIndex_exact q11EdgeEndpointPi082P02AtanRatio_exact q11EdgeEndpointPi082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P02AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P02AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P02AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P02AtanSeries.lo) = q11EdgeEndpointPi082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P02AtanSeries.hi) = q11EdgeEndpointPi082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P02AtanPositive_exact : atanP q11EdgeEndpointPi082P02AtanMagnitude = q11EdgeEndpointPi082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P02AtanMagnitude q11EdgeEndpointPi082P02AtanReduced q11EdgeEndpointPi082P02AtanShifted q11EdgeEndpointPi082P02AtanPositive
    q11EdgeEndpointPi082P02AtanReduced_exact q11EdgeEndpointPi082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P02AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P02AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P02AtanShifted.lo = q11EdgeEndpointPi082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P02AtanShifted.hi = q11EdgeEndpointPi082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P02AtanValue_exact : atanI q11EdgeEndpointPi082P02AtanArgument = q11EdgeEndpointPi082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P02AtanArgument q11EdgeEndpointPi082P02AtanMagnitude q11EdgeEndpointPi082P02AtanPositive q11EdgeEndpointPi082P02AtanValue
    q11EdgeEndpointPi082P02AtanMagnitude_exact q11EdgeEndpointPi082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P02AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P02AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P02AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P02AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P02AtanPositive.lo) = q11EdgeEndpointPi082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P02AtanPositive.hi) = q11EdgeEndpointPi082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P02 : EV := ⟨⟨((511325145415 : Rat) / 549755813888), ((63915643177 : Rat) / 68719476736)⟩, ⟨((-946625132117 : Rat) / 2199023255552), ((-473312566057 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P02AtU_exact : edge q11EdgeEndpointPi082P02U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P02 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P02U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P02LogArgument q11EdgeEndpointPi082P02AtanArgument q11EdgeEndpointPi082P02LogValue q11EdgeEndpointPi082P02AtanValue q11EdgeEndpointPi082P02
    q11EdgeEndpointPi082P02LogArgument_exact q11EdgeEndpointPi082P02AtanArgument_exact q11EdgeEndpointPi082P02LogValue_exact q11EdgeEndpointPi082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P02U = N3.frac (-3251) (5000) := by simp only [q11EdgeEndpointPi082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3251 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P02LogValue.lo = N3.frac (-946625132117) (1099511627776) := by simp only [q11EdgeEndpointPi082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P02LogValue.hi = N3.frac (-473312566057) (549755813888) := by simp only [q11EdgeEndpointPi082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-946625132117 : Int) * (2199023255552 : Int) = (-946625132117 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) = N3.frac (-946625132117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-473312566057 : Int) * (1099511627776 : Int) = (-473312566057 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) = N3.frac (-473312566057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P02AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P02AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-473312566057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1572824193833 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1572824193833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3251 : Int) * (-1572824193833 : Int) * (5497558138880000 : Int) = (5113251454151083 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) - (1 : Rat))) = N3.frac (5113251454151083) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5113251454151083 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (5113251454151083 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.lo)) = N3.frac (5113251454151083) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-946625132117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3145648387669 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) - (1 : Rat)) = N3.frac (-3145648387669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3251 : Int) * (-3145648387669 : Int) * (10995116277760000 : Int) = (10226502908311919 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) - (1 : Rat))) = N3.frac (10226502908311919) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10226502908311919 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (10226502908311919 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.hi)) = N3.frac (10226502908311919) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt79 : (1022650290830 : Int) * 5497558138880000 ≤ (5113251454151083 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5113251454151083 : Int) * 1099511627776 < ((1022650290830 : Int)+1) * 5497558138880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.lo))) = N3.frac (1022650290830) 1099511627776 := root129_rdn_cert (1022650290830 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((1022650290832 : Int)-1) * 10995116277760000 < (10226502908311919 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10226502908311919 : Int) * 1099511627776 ≤ (1022650290832 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.hi))) = N3.frac (1022650290832) 1099511627776 := root129_rup_cert (1022650290832 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P02.g.lo = N3.frac (511325145415) (549755813888) := by simp only [q11EdgeEndpointPi082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1022650290830 : Int) * 549755813888 = (511325145415 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.lo))) = q11EdgeEndpointPi082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P02.g.hi = N3.frac (63915643177) (68719476736) := by simp only [q11EdgeEndpointPi082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1022650290832 : Int) * 68719476736 = (63915643177 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P02AtanValue.hi))) = q11EdgeEndpointPi082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P02.l.lo = N3.frac (-946625132117) (2199023255552) := by simp only [q11EdgeEndpointPi082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-946625132117 : Int) * 2199023255552 = (-946625132117 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.lo) = q11EdgeEndpointPi082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P02.l.hi = N3.frac (-473312566057) (1099511627776) := by simp only [q11EdgeEndpointPi082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-473312566057 : Int) * 1099511627776 = (-473312566057 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P02LogValue.hi) = q11EdgeEndpointPi082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P02.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P02AtanValue.lo = q11EdgeEndpointPi082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P02.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P02AtanValue.hi = q11EdgeEndpointPi082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P02_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 2) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P02 := by
  rw [q11EdgeEndpointPi082P02U_exact]
  exact q11EdgeEndpointPi082P02AtU_exact

end Li2Lean.P0.Q11Data
end
