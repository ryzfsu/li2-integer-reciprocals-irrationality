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

def q11EdgeEndpointPi082P00U : Rat := ((-2001 : Rat) / 5000)
def q11EdgeEndpointPi082P00LogArgument : Rat := ((4004001 : Rat) / 25000000)
def q11EdgeEndpointPi082P00AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P00U_exact : q11EdgeEndpointPi082X - pinnedEdge 0 = q11EdgeEndpointPi082P00U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (8 : Int) * 5000) * (5000 : Int) = (-2001 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 0) = N3.frac (-2001) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P00U = N3.frac (-2001) (5000) := by simp only [q11EdgeEndpointPi082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2001 : Int) * 5000 = (-2001 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 0) = q11EdgeEndpointPi082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P00LogArgument_exact : q11EdgeEndpointPi082P00U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P00LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P00U = N3.frac (-2001) (5000) := by simp only [q11EdgeEndpointPi082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2001 : Int) * (-2001 : Int) * (25000000 : Int) = (4004001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00U * q11EdgeEndpointPi082P00U) = N3.frac (4004001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00U ^ 2) = (q11EdgeEndpointPi082P00U * q11EdgeEndpointPi082P00U) := pow_two q11EdgeEndpointPi082P00U
  have hBridge8 : (q11EdgeEndpointPi082P00U ^ 2) = N3.frac (4004001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4004001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (4004001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P00U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (4004001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P00LogArgument = N3.frac (4004001) (25000000) := by simp only [q11EdgeEndpointPi082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4004001 : Int) * 25000000 = (4004001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P00U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P00AtanArgument_exact : q11EdgeEndpointPi082P00U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P00AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P00U = N3.frac (-2001) (5000) := by simp only [q11EdgeEndpointPi082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P00U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P00U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P00U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P00AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P00LogK : Int := -3
def q11EdgeEndpointPi082P00LogDown : Rat := ((176097826285 : Rat) / 137438953472)
def q11EdgeEndpointPi082P00LogUp : Rat := ((1408782610281 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P00LogY : Rat := ((38658872813 : Rat) / 313536779757)
theorem q11EdgeEndpointPi082P00LogK_exact : logRed q11EdgeEndpointPi082P00LogArgument = q11EdgeEndpointPi082P00LogK := by
  have hBridge1 : q11EdgeEndpointPi082P00LogArgument = N3.frac (4004001) (25000000) := by simp only [q11EdgeEndpointPi082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (11996001 : Int) * 4004001 + (-1921280 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P00LogArgument.num = (4004001 : Int) ∧ q11EdgeEndpointPi082P00LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (11996001) (-1921280) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 21 ≤ 4004001 := by decide +kernel
  have hInt6 : (4004001 : Nat) < 2 ^ (21 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4004001 = 21 := N3.log2 hInt5 hInt6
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
  have hInt22 : (4004001 : Int) * 8 * (3125000 : Int) = (4004001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P00LogArgument / pow2z (-3 : Int)) = N3.frac (4004001) (3125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (4004001 : Int) * 3 ≤ (4 : Int) * 3125000 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P00LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (3125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 3125000 ≤ (4004001 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (21 : Int) - 24 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4004001 : Int) - (Nat.log2 25000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpointPi082P00LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeEndpointPi082P00LogDown_exact : rdn (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK) = q11EdgeEndpointPi082P00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpointPi082P00LogK = pow2z (-3 : Int) := by simp only [q11EdgeEndpointPi082P00LogK]
  have hBridge9 : pow2z q11EdgeEndpointPi082P00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpointPi082P00LogArgument = N3.frac (4004001) (25000000) := by simp only [q11EdgeEndpointPi082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4004001 : Int) * 8 * (3125000 : Int) = (4004001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK) = N3.frac (4004001) (3125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125000 : Nat) := by decide +kernel
  have hInt18 : (1408782610280 : Int) * 3125000 ≤ (4004001 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (4004001 : Int) * 1099511627776 < ((1408782610280 : Int)+1) * 3125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK)) = N3.frac (1408782610280) 1099511627776 := root129_rdn_cert (1408782610280 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpointPi082P00LogDown = N3.frac (176097826285) (137438953472) := by simp only [q11EdgeEndpointPi082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1408782610280 : Int) * 137438953472 = (176097826285 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK)) = q11EdgeEndpointPi082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpointPi082P00LogUp_exact : rup (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK) = q11EdgeEndpointPi082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeEndpointPi082P00LogK = pow2z (-3 : Int) := by simp only [q11EdgeEndpointPi082P00LogK]
  have hBridge16 : pow2z q11EdgeEndpointPi082P00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpointPi082P00LogArgument = N3.frac (4004001) (25000000) := by simp only [q11EdgeEndpointPi082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4004001 : Int) * 8 * (3125000 : Int) = (4004001 : Int) * 25000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK) = N3.frac (4004001) (3125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125000 : Nat) := by decide +kernel
  have hInt25 : ((1408782610281 : Int)-1) * 3125000 < (4004001 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (4004001 : Int) * 1099511627776 ≤ (1408782610281 : Int) * 3125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK)) = N3.frac (1408782610281) 1099511627776 := root129_rup_cert (1408782610281 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpointPi082P00LogUp = N3.frac (1408782610281) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1408782610281 : Int) * 1099511627776 = (1408782610281 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpointPi082P00LogArgument / pow2z q11EdgeEndpointPi082P00LogK)) = q11EdgeEndpointPi082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpointPi082P00LogY_exact : logCoordinate q11EdgeEndpointPi082P00LogDown = q11EdgeEndpointPi082P00LogY := by
  have hBridge1 : q11EdgeEndpointPi082P00LogDown = N3.frac (176097826285) (137438953472) := by simp only [q11EdgeEndpointPi082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((176097826285 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (38658872813 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P00LogDown - (1 : Rat)) = N3.frac (38658872813) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((176097826285 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (313536779757 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P00LogDown + (1 : Rat)) = N3.frac (313536779757) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38658872813 : Int) * 137438953472 * (313536779757 : Int) = (38658872813 : Int) * 137438953472 * (313536779757 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P00LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P00LogDown + (1 : Rat))) = N3.frac (38658872813) (313536779757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P00LogDown = ((q11EdgeEndpointPi082P00LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P00LogDown = N3.frac (38658872813) (313536779757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38658872813 : Int) * 313536779757 = (38658872813 : Int) * 313536779757 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P00LogDown = q11EdgeEndpointPi082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P00LogH0 : Rat := ((322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788 : Rat) / 321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715)
def q11EdgeEndpointPi082P00LogH1 : Rat := ((1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417 : Rat) / 3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035)
def q11EdgeEndpointPi082P00LogH2 : Rat := ((6723191298806359347095647814535081081575468776145051849243870159200288 : Rat) / 33250563173997627297313317168692861452476611524075547003472078779912715)
def q11EdgeEndpointPi082P00LogH3 : Rat := ((9779625420670180282611958146937890033354804821 : Rat) / 67647540930288837398979808747735481867222610807)
def q11EdgeEndpointPi082P00LogH4 : Rat := ((11058676877664951207740 : Rat) / 98305312260389524979049)
def q11EdgeEndpointPi082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P00LogP1 : Rat := ((1494508447171710532969 : Rat) / 98305312260389524979049)
def q11EdgeEndpointPi082P00LogP2 : Rat := ((2233555498667597492951569485418498035954961 : Rat) / 9663934418612691056997115535390783123888944401)
def q11EdgeEndpointPi082P00LogP3 : Rat := ((3338067559985546703504197292750870862033846297820873078189609209 : Rat) / 950016090685646494208951919105510327213617472116444200099202250854649)
def q11EdgeEndpointPi082P00LogP4 : Rat := ((4988770165628260106111674956366255106982533847851696723385112050028329829915220511521 : Rat) / 93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801)
def q11EdgeEndpointPi082P00LogP5 : Rat := ((7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849 : Rat) / 9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249)
def q11EdgeEndpointPi082P00LogP6 : Rat := ((11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681 : Rat) / 902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201)
theorem q11EdgeEndpointPi082P00LogH6_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 6 0 = q11EdgeEndpointPi082P00LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P00LogH5_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 5 1 = q11EdgeEndpointPi082P00LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494508447171710532969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 98305312260389524979049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH6)) = q11EdgeEndpointPi082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 5 0 q11EdgeEndpointPi082P00LogH6 q11EdgeEndpointPi082P00LogH5 q11EdgeEndpointPi082P00LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P00LogH4_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 4 2 = q11EdgeEndpointPi082P00LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH4 = N3.frac (11058676877664951207740) (98305312260389524979049) := by simp only [q11EdgeEndpointPi082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494508447171710532969 : Int) * (1 : Int) * (98305312260389524979049 : Int) = (135864404288337321179 : Int) * 98305312260389524979049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH5) = N3.frac (135864404288337321179) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 98305312260389524979049 + (135864404288337321179 : Int) * 9) * (98305312260389524979049 : Int) = (11058676877664951207740 : Int) * 9 * 98305312260389524979049 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH5)) = N3.frac (11058676877664951207740) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11058676877664951207740 : Int) * 98305312260389524979049 = (11058676877664951207740 : Int) * 98305312260389524979049 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH5)) = q11EdgeEndpointPi082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 4 1 q11EdgeEndpointPi082P00LogH5 q11EdgeEndpointPi082P00LogH4 q11EdgeEndpointPi082P00LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P00LogH3_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 3 3 = q11EdgeEndpointPi082P00LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH3 = N3.frac (9779625420670180282611958146937890033354804821) (67647540930288837398979808747735481867222610807) := by simp only [q11EdgeEndpointPi082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P00LogH4 = N3.frac (11058676877664951207740) (98305312260389524979049) := by simp only [q11EdgeEndpointPi082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9663934418612691056997115535390783123888944401 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494508447171710532969 : Int) * (11058676877664951207740 : Int) * (9663934418612691056997115535390783123888944401 : Int) = (16527286008212746516406087363872415637980060 : Int) * 98305312260389524979049 * 98305312260389524979049 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH4) = N3.frac (16527286008212746516406087363872415637980060) (9663934418612691056997115535390783123888944401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9663934418612691056997115535390783123888944401 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67647540930288837398979808747735481867222610807 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9663934418612691056997115535390783123888944401 + (16527286008212746516406087363872415637980060 : Int) * 7) * (67647540930288837398979808747735481867222610807 : Int) = (9779625420670180282611958146937890033354804821 : Int) * 7 * 9663934418612691056997115535390783123888944401 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH4)) = N3.frac (9779625420670180282611958146937890033354804821) (67647540930288837398979808747735481867222610807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67647540930288837398979808747735481867222610807 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67647540930288837398979808747735481867222610807 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9779625420670180282611958146937890033354804821 : Int) * 67647540930288837398979808747735481867222610807 = (9779625420670180282611958146937890033354804821 : Int) * 67647540930288837398979808747735481867222610807 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH4)) = q11EdgeEndpointPi082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 3 2 q11EdgeEndpointPi082P00LogH4 q11EdgeEndpointPi082P00LogH3 q11EdgeEndpointPi082P00LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P00LogH2_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 2 4 = q11EdgeEndpointPi082P00LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH2 = N3.frac (6723191298806359347095647814535081081575468776145051849243870159200288) (33250563173997627297313317168692861452476611524075547003472078779912715) := by simp only [q11EdgeEndpointPi082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P00LogH3 = N3.frac (9779625420670180282611958146937890033354804821) (67647540930288837398979808747735481867222610807) := by simp only [q11EdgeEndpointPi082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67647540930288837398979808747735481867222610807 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6650112634799525459462663433738572290495322304815109400694415755982543 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494508447171710532969 : Int) * (9779625420670180282611958146937890033354804821 : Int) * (6650112634799525459462663433738572290495322304815109400694415755982543 : Int) = (14615732801366777526596876159301758216029294265988489709890880643549 : Int) * 98305312260389524979049 * 67647540930288837398979808747735481867222610807 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH3) = N3.frac (14615732801366777526596876159301758216029294265988489709890880643549) (6650112634799525459462663433738572290495322304815109400694415755982543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6650112634799525459462663433738572290495322304815109400694415755982543 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33250563173997627297313317168692861452476611524075547003472078779912715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6650112634799525459462663433738572290495322304815109400694415755982543 + (14615732801366777526596876159301758216029294265988489709890880643549 : Int) * 5) * (33250563173997627297313317168692861452476611524075547003472078779912715 : Int) = (6723191298806359347095647814535081081575468776145051849243870159200288 : Int) * 5 * 6650112634799525459462663433738572290495322304815109400694415755982543 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH3)) = N3.frac (6723191298806359347095647814535081081575468776145051849243870159200288) (33250563173997627297313317168692861452476611524075547003472078779912715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33250563173997627297313317168692861452476611524075547003472078779912715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33250563173997627297313317168692861452476611524075547003472078779912715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6723191298806359347095647814535081081575468776145051849243870159200288 : Int) * 33250563173997627297313317168692861452476611524075547003472078779912715 = (6723191298806359347095647814535081081575468776145051849243870159200288 : Int) * 33250563173997627297313317168692861452476611524075547003472078779912715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH3)) = q11EdgeEndpointPi082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 2 3 q11EdgeEndpointPi082P00LogH3 q11EdgeEndpointPi082P00LogH2 q11EdgeEndpointPi082P00LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P00LogH1_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 1 5 = q11EdgeEndpointPi082P00LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH1 = N3.frac (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417) (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035) := by simp only [q11EdgeEndpointPi082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P00LogH2 = N3.frac (6723191298806359347095647814535081081575468776145051849243870159200288) (33250563173997627297313317168692861452476611524075547003472078779912715) := by simp only [q11EdgeEndpointPi082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33250563173997627297313317168692861452476611524075547003472078779912715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494508447171710532969 : Int) * (6723191298806359347095647814535081081575468776145051849243870159200288 : Int) * (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) = (10047866188017447822722433872776096602698572991398484795695819522181869165525252331298295072 : Int) * 98305312260389524979049 * 33250563173997627297313317168692861452476611524075547003472078779912715 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH2) = N3.frac (10047866188017447822722433872776096602698572991398484795695819522181869165525252331298295072) (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 + (10047866188017447822722433872776096602698572991398484795695819522181869165525252331298295072 : Int) * 3) * (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) = (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417 : Int) * 3 * 3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH2)) = N3.frac (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417) (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417 : Int) * 3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 = (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417 : Int) * 3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH2)) = q11EdgeEndpointPi082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 1 4 q11EdgeEndpointPi082P00LogH2 q11EdgeEndpointPi082P00LogH1 q11EdgeEndpointPi082P00LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P00LogH0_exact : hsum (q11EdgeEndpointPi082P00LogY ^ 2) 0 6 = q11EdgeEndpointPi082P00LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge8 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P00LogH0 = N3.frac (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788) (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715) := by simp only [q11EdgeEndpointPi082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P00LogH1 = N3.frac (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417) (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035) := by simp only [q11EdgeEndpointPi082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494508447171710532969 : Int) * (1099616864739232577451123893885886937096949981350382807402265168874268515777654544928772864417 : Int) * (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) = (1643386693005255337204360798134169736945545651500831831268268264007693208301122927838189706626076975091187845464073 : Int) * 98305312260389524979049 * 3268706995653645388885204380039332521482754225076952967819708048056259939836387877792423708035 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH1) = N3.frac (1643386693005255337204360798134169736945545651500831831268268264007693208301122927838189706626076975091187845464073) (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 + (1643386693005255337204360798134169736945545651500831831268268264007693208301122927838189706626076975091187845464073 : Int) * 1) * (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) = (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788 : Int) * 1 * 321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH1)) = N3.frac (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788) (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788 : Int) * 321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 = (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788 : Int) * 321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P00LogY ^ 2) * q11EdgeEndpointPi082P00LogH1)) = q11EdgeEndpointPi082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 0 5 q11EdgeEndpointPi082P00LogH1 q11EdgeEndpointPi082P00LogH0 q11EdgeEndpointPi082P00LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P00LogP0_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P00LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P00LogP1_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P00LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP1 = N3.frac (1494508447171710532969) (98305312260389524979049) := by simp only [q11EdgeEndpointPi082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge10 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1494508447171710532969 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 1 * 98305312260389524979049 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00LogP0 * (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1494508447171710532969 : Int) * 98305312260389524979049 = (1494508447171710532969 : Int) * 98305312260389524979049 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00LogP0 * (q11EdgeEndpointPi082P00LogY ^ 2)) = q11EdgeEndpointPi082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 0 q11EdgeEndpointPi082P00LogP0 q11EdgeEndpointPi082P00LogP1 q11EdgeEndpointPi082P00LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P00LogP2_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P00LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP2 = N3.frac (2233555498667597492951569485418498035954961) (9663934418612691056997115535390783123888944401) := by simp only [q11EdgeEndpointPi082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00LogP1 = N3.frac (1494508447171710532969) (98305312260389524979049) := by simp only [q11EdgeEndpointPi082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge10 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge9.trans hBridge8
  have hInt11 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9663934418612691056997115535390783123888944401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1494508447171710532969 : Int) * (1494508447171710532969 : Int) * (9663934418612691056997115535390783123888944401 : Int) = (2233555498667597492951569485418498035954961 : Int) * 98305312260389524979049 * 98305312260389524979049 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00LogP1 * (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (2233555498667597492951569485418498035954961) (9663934418612691056997115535390783123888944401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9663934418612691056997115535390783123888944401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9663934418612691056997115535390783123888944401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2233555498667597492951569485418498035954961 : Int) * 9663934418612691056997115535390783123888944401 = (2233555498667597492951569485418498035954961 : Int) * 9663934418612691056997115535390783123888944401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00LogP1 * (q11EdgeEndpointPi082P00LogY ^ 2)) = q11EdgeEndpointPi082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 1 q11EdgeEndpointPi082P00LogP1 q11EdgeEndpointPi082P00LogP2 q11EdgeEndpointPi082P00LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P00LogP3_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P00LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP3 = N3.frac (3338067559985546703504197292750870862033846297820873078189609209) (950016090685646494208951919105510327213617472116444200099202250854649) := by simp only [q11EdgeEndpointPi082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00LogP2 = N3.frac (2233555498667597492951569485418498035954961) (9663934418612691056997115535390783123888944401) := by simp only [q11EdgeEndpointPi082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge10 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge9.trans hBridge8
  have hInt11 : (9663934418612691056997115535390783123888944401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (950016090685646494208951919105510327213617472116444200099202250854649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2233555498667597492951569485418498035954961 : Int) * (1494508447171710532969 : Int) * (950016090685646494208951919105510327213617472116444200099202250854649 : Int) = (3338067559985546703504197292750870862033846297820873078189609209 : Int) * 9663934418612691056997115535390783123888944401 * 98305312260389524979049 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00LogP2 * (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (3338067559985546703504197292750870862033846297820873078189609209) (950016090685646494208951919105510327213617472116444200099202250854649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (950016090685646494208951919105510327213617472116444200099202250854649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (950016090685646494208951919105510327213617472116444200099202250854649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3338067559985546703504197292750870862033846297820873078189609209 : Int) * 950016090685646494208951919105510327213617472116444200099202250854649 = (3338067559985546703504197292750870862033846297820873078189609209 : Int) * 950016090685646494208951919105510327213617472116444200099202250854649 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00LogP2 * (q11EdgeEndpointPi082P00LogY ^ 2)) = q11EdgeEndpointPi082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 2 q11EdgeEndpointPi082P00LogP2 q11EdgeEndpointPi082P00LogP3 q11EdgeEndpointPi082P00LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P00LogP4_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P00LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP4 = N3.frac (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521) (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801) := by simp only [q11EdgeEndpointPi082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00LogP3 = N3.frac (3338067559985546703504197292750870862033846297820873078189609209) (950016090685646494208951919105510327213617472116444200099202250854649) := by simp only [q11EdgeEndpointPi082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge10 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge9.trans hBridge8
  have hInt11 : (950016090685646494208951919105510327213617472116444200099202250854649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3338067559985546703504197292750870862033846297820873078189609209 : Int) * (1494508447171710532969 : Int) * (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 : Int) = (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521 : Int) * 950016090685646494208951919105510327213617472116444200099202250854649 * 98305312260389524979049 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00LogP3 * (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521) (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521 : Int) * 93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 = (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521 : Int) * 93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00LogP3 * (q11EdgeEndpointPi082P00LogY ^ 2)) = q11EdgeEndpointPi082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 3 q11EdgeEndpointPi082P00LogP3 q11EdgeEndpointPi082P00LogP4 q11EdgeEndpointPi082P00LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P00LogP5_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P00LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP5 = N3.frac (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849) (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249) := by simp only [q11EdgeEndpointPi082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00LogP4 = N3.frac (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521) (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801) := by simp only [q11EdgeEndpointPi082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge10 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge9.trans hBridge8
  have hInt11 : (93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4988770165628260106111674956366255106982533847851696723385112050028329829915220511521 : Int) * (1494508447171710532969 : Int) * (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 : Int) = (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849 : Int) * 93391628447247011111005839429695214899507263573627227651991658515893141138182510794069248801 * 98305312260389524979049 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00LogP4 * (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849) (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849 : Int) * 9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 = (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849 : Int) * 9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00LogP4 * (q11EdgeEndpointPi082P00LogY ^ 2)) = q11EdgeEndpointPi082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 4 q11EdgeEndpointPi082P00LogP4 q11EdgeEndpointPi082P00LogP5 q11EdgeEndpointPi082P00LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P00LogP6_exact : (q11EdgeEndpointPi082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P00LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P00LogP6 = N3.frac (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681) (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201) := by simp only [q11EdgeEndpointPi082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00LogP5 = N3.frac (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849) (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249) := by simp only [q11EdgeEndpointPi082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge10 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge9.trans hBridge8
  have hInt11 : (9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7455759153529648174496889495156320884133225001064362556769969592852234076060519054979458952005431714835849 : Int) * (1494508447171710532969 : Int) * (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 : Int) = (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681 : Int) * 9180893197012894736733384452224350837141034752435734234651087068040241416627809570717171401976933640752664693370249 * 98305312260389524979049 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00LogP5 * (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681) (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681 : Int) * 902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 = (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681 : Int) * 902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00LogP5 * (q11EdgeEndpointPi082P00LogY ^ 2)) = q11EdgeEndpointPi082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00LogY ^ 2) 5 q11EdgeEndpointPi082P00LogP5 q11EdgeEndpointPi082P00LogP6 q11EdgeEndpointPi082P00LogP5_exact hBridge19
def q11EdgeEndpointPi082P00LogPositive : QI := ⟨((-2013845391401 : Rat) / 1099511627776), ((-2013845391393 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P00LogPositive_exact : logPos q11EdgeEndpointPi082P00LogArgument q11EdgeEndpointPi082P00LogK = q11EdgeEndpointPi082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P00LogArgument q11EdgeEndpointPi082P00LogK q11EdgeEndpointPi082P00LogDown q11EdgeEndpointPi082P00LogUp q11EdgeEndpointPi082P00LogY q11EdgeEndpointPi082P00LogH0 q11EdgeEndpointPi082P00LogP6 q11EdgeEndpointPi082P00LogPositive
    q11EdgeEndpointPi082P00LogDown_exact q11EdgeEndpointPi082P00LogUp_exact q11EdgeEndpointPi082P00LogY_exact q11EdgeEndpointPi082P00LogH0_exact q11EdgeEndpointPi082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00LogDown = N3.frac (176097826285) (137438953472) := by simp only [q11EdgeEndpointPi082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P00LogUp = N3.frac (1408782610281) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P00LogY = N3.frac (38658872813) (313536779757) := by simp only [q11EdgeEndpointPi082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P00LogH0 = N3.frac (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788) (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715) := by simp only [q11EdgeEndpointPi082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P00LogP6 = N3.frac (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681) (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201) := by simp only [q11EdgeEndpointPi082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (176097826285 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (313536779757 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 313536779757 ≤ (38658872813 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38658872813 : Int) * (322974648588456571122872816625986449036881761986751530044056315645416142790274457902939188775818754401434452113422788 : Int) * (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) = (12485835861604512563013228813119081923978318382765165591006321393145524670586267201432248797757774396345138429009150611387862644 : Int) * 313536779757 * 321331261895451315785668455827852279299936216335250698212788047381408449581973334975100999069192677426343264267958715 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0) = N3.frac (12485835861604512563013228813119081923978318382765165591006321393145524670586267201432248797757774396345138429009150611387862644) (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (12485835861604512563013228813119081923978318382765165591006321393145524670586267201432248797757774396345138429009150611387862644 : Int) * (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) = (24971671723209025126026457626238163847956636765530331182012642786291049341172534402864497595515548792690276858018301222775725288 : Int) * 1 * 100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) = N3.frac (24971671723209025126026457626238163847956636765530331182012642786291049341172534402864497595515548792690276858018301222775725288) (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (282976529353217558801286813762521917934063599352179937773019069693053661573301267954859952235050574844344170089094967676863179615220853201846278872157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38658872813 : Int) * (11142695035027861439664807511322605955425602240425975192296793879346033647416267256933953826091188397699982420053902256137605681 : Int) * (282976529353217558801286813762521917934063599352179937773019069693053661573301267954859952235050574844344170089094967676863179615220853201846278872157 : Int) = (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * 313536779757 * 902530572561638503571303405394252774570393379598991636692747936651615195447385025924468936418548810745748971142434924746228708250924913201 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) = N3.frac (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653) (282976529353217558801286813762521917934063599352179937773019069693053661573301267954859952235050574844344170089094967676863179615220853201846278872157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (313536779757 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (38658872813 : Int) * (38658872813 : Int) * (98305312260389524979049 : Int) = (1494508447171710532969 : Int) * 313536779757 * 313536779757 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) = N3.frac (1494508447171710532969) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082P00LogY ^ 2) = (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogY) := pow_two q11EdgeEndpointPi082P00LogY
  have hBridge38 : (q11EdgeEndpointPi082P00LogY ^ 2) = N3.frac (1494508447171710532969) (98305312260389524979049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 98305312260389524979049 - (1494508447171710532969 : Int) * 1) * (98305312260389524979049 : Int) = (96810803813217814446080 : Int) * 1 * 98305312260389524979049 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2)) = N3.frac (96810803813217814446080) (98305312260389524979049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (282976529353217558801286813762521917934063599352179937773019069693053661573301267954859952235050574844344170089094967676863179615220853201846278872157 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (98305312260389524979049 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (278674515517489965568158204618599574034071958552932945298465946797183027084467578521113171627474215682292767145417633168673769354946103585055115837440 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (96810803813217814446080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * 98305312260389524979049 * (278674515517489965568158204618599574034071958552932945298465946797183027084467578521113171627474215682292767145417633168673769354946103585055115837440 : Int) = (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * 282976529353217558801286813762521917934063599352179937773019069693053661573301267954859952235050574844344170089094967676863179615220853201846278872157 * (96810803813217814446080 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))) = N3.frac (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653) (278674515517489965568158204618599574034071958552932945298465946797183027084467578521113171627474215682292767145417633168673769354946103585055115837440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (278674515517489965568158204618599574034071958552932945298465946797183027084467578521113171627474215682292767145417633168673769354946103585055115837440 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * (139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 : Int) = (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * 1 * 278674515517489965568158204618599574034071958552932945298465946797183027084467578521113171627474215682292767145417633168673769354946103585055115837440 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2)))) = N3.frac (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653) (139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeEndpointPi082P00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeEndpointPi082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeEndpointPi082P00LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeEndpointPi082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1408782610281 : Int) * 137438953472 - (176097826285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082P00LogUp - q11EdgeEndpointPi082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1408782610280 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (176097826285 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1408782610280 : Int) = (1 : Int) * 1099511627776 * (176097826285 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082P00LogUp - q11EdgeEndpointPi082P00LogDown) / q11EdgeEndpointPi082P00LogDown) = N3.frac (1) (1408782610280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (325120268103738293162851238721699503039750618311755102848210271263380198265212174941298700232053251629341561669653905363452730914103787515897635143680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((24971671723209025126026457626238163847956636765530331182012642786291049341172534402864497595515548792690276858018301222775725288 : Int) * 139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 - (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * 100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255) * (325120268103738293162851238721699503039750618311755102848210271263380198265212174941298700232053251629341561669653905363452730914103787515897635143680 : Int) = (80584253735117142633336471837248853195729948083292756661297573788669561703305265380740451637474128964598231146736717310028862162932912772076906697511 : Int) * 100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 * 139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) = N3.frac (80584253735117142633336471837248853195729948083292756661297573788669561703305265380740451637474128964598231146736717310028862162932912772076906697511) (325120268103738293162851238721699503039750618311755102848210271263380198265212174941298700232053251629341561669653905363452730914103787515897635143680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082P00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (325120268103738293162851238721699503039750618311755102848210271263380198265212174941298700232053251629341561669653905363452730914103787515897635143680 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (31005884943364934269223331329507780364966451483893881115742709280336398912926881307725782416539502299245983283009901558251641360674265624608768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((80584253735117142633336471837248853195729948083292756661297573788669561703305265380740451637474128964598231146736717310028862162932912772076906697511 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 325120268103738293162851238721699503039750618311755102848210271263380198265212174941298700232053251629341561669653905363452730914103787515897635143680) * (31005884943364934269223331329507780364966451483893881115742709280336398912926881307725782416539502299245983283009901558251641360674265624608768000000000000000000000 : Int) = (-56789811878383827287905401502972925663935050195320649059356762169267277114211109616900289682564142420780387324595202552426204542677742227683912663487066381533346697 : Int) * 325120268103738293162851238721699503039750618311755102848210271263380198265212174941298700232053251629341561669653905363452730914103787515897635143680 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogK : Rat) * L2.hi)) = N3.frac (-56789811878383827287905401502972925663935050195320649059356762169267277114211109616900289682564142420780387324595202552426204542677742227683912663487066381533346697) (31005884943364934269223331329507780364966451483893881115742709280336398912926881307725782416539502299245983283009901558251641360674265624608768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (195072160862242975897710743233019701823850370987053061708926162758028118959127304964779220139231950977604937001792343218071638548462272509538581086208 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((24971671723209025126026457626238163847956636765530331182012642786291049341172534402864497595515548792690276858018301222775725288 : Int) * 139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 + (430764030153188675307388866932347681042514704296555621900494971929315182391483961953026113304073973206704882109199747924357446648125250653 : Int) * 100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255) * (195072160862242975897710743233019701823850370987053061708926162758028118959127304964779220139231950977604937001792343218071638548462272509538581086208 : Int) = (48350552242276424864430811393210000744848542356894695168808900014523122943385241739140426075952950496010345813020804055923076591947948513860894720335 : Int) * 100749169089953005557606988051919603201194551605253403840923399532746741633042012245535027023988126506020533638663419456923732255 * 139337257758744982784079102309299787017035979276466472649232973398591513542233789260556585813737107841146383572708816584336884677473051792527557918720 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) = N3.frac (48350552242276424864430811393210000744848542356894695168808900014523122943385241739140426075952950496010345813020804055923076591947948513860894720335) (195072160862242975897710743233019701823850370987053061708926162758028118959127304964779220139231950977604937001792343218071638548462272509538581086208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (195072160862242975897710743233019701823850370987053061708926162758028118959127304964779220139231950977604937001792343218071638548462272509538581086208 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1408782610280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (975360804311214879488553716165098509119251854935265308544630813790140594795636524823896100696159754888024685008961716090358192742311362547692905431040 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((48350552242276424864430811393210000744848542356894695168808900014523122943385241739140426075952950496010345813020804055923076591947948513860894720335 : Int) * 1408782610280 + (1 : Int) * 195072160862242975897710743233019701823850370987053061708926162758028118959127304964779220139231950977604937001792343218071638548462272509538581086208) * (975360804311214879488553716165098509119251854935265308544630813790140594795636524823896100696159754888024685008961716090358192742311362547692905431040 : Int) = (241752761212074467340298892551724928936569203697706159855689216346678729576821070993885293700706519620996537402441090582147426588090170586586850133643 : Int) * 195072160862242975897710743233019701823850370987053061708926162758028118959127304964779220139231950977604937001792343218071638548462272509538581086208 * 1408782610280 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogUp - q11EdgeEndpointPi082P00LogDown) / q11EdgeEndpointPi082P00LogDown)) = N3.frac (241752761212074467340298892551724928936569203697706159855689216346678729576821070993885293700706519620996537402441090582147426588090170586586850133643) (975360804311214879488553716165098509119251854935265308544630813790140594795636524823896100696159754888024685008961716090358192742311362547692905431040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082P00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (975360804311214879488553716165098509119251854935265308544630813790140594795636524823896100696159754888024685008961716090358192742311362547692905431040 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (93017654830094802807669993988523341094899354451681643347228127841009196738780643923177347249618506897737949849029704674754924082022796873826304000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((241752761212074467340298892551724928936569203697706159855689216346678729576821070993885293700706519620996537402441090582147426588090170586586850133643 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 975360804311214879488553716165098509119251854935265308544630813790140594795636524823896100696159754888024685008961716090358192742311362547692905431040) * (93017654830094802807669993988523341094899354451681643347228127841009196738780643923177347249618506897737949849029704674754924082022796873826304000000000000000000000 : Int) = (-170369435634510322859198119081356824974226546784585300621296695414216260016135376647614553838048963908070843726532245200315559528538453064484537842895649857982467429 : Int) * 975360804311214879488553716165098509119251854935265308544630813790140594795636524823896100696159754888024685008961716090358192742311362547692905431040 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogUp - q11EdgeEndpointPi082P00LogDown) / q11EdgeEndpointPi082P00LogDown)) + ((q11EdgeEndpointPi082P00LogK : Rat) * L2.lo)) = N3.frac (-170369435634510322859198119081356824974226546784585300621296695414216260016135376647614553838048963908070843726532245200315559528538453064484537842895649857982467429) (93017654830094802807669993988523341094899354451681643347228127841009196738780643923177347249618506897737949849029704674754924082022796873826304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (31005884943364934269223331329507780364966451483893881115742709280336398912926881307725782416539502299245983283009901558251641360674265624608768000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-2013845391401 : Int) * 31005884943364934269223331329507780364966451483893881115742709280336398912926881307725782416539502299245983283009901558251641360674265624608768000000000000000000000 ≤ (-56789811878383827287905401502972925663935050195320649059356762169267277114211109616900289682564142420780387324595202552426204542677742227683912663487066381533346697 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-56789811878383827287905401502972925663935050195320649059356762169267277114211109616900289682564142420780387324595202552426204542677742227683912663487066381533346697 : Int) * 1099511627776 < ((-2013845391401 : Int)+1) * 31005884943364934269223331329507780364966451483893881115742709280336398912926881307725782416539502299245983283009901558251641360674265624608768000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogK : Rat) * L2.hi))) = N3.frac (-2013845391401) 1099511627776 := root129_rdn_cert (-2013845391401 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (93017654830094802807669993988523341094899354451681643347228127841009196738780643923177347249618506897737949849029704674754924082022796873826304000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-2013845391393 : Int)-1) * 93017654830094802807669993988523341094899354451681643347228127841009196738780643923177347249618506897737949849029704674754924082022796873826304000000000000000000000 < (-170369435634510322859198119081356824974226546784585300621296695414216260016135376647614553838048963908070843726532245200315559528538453064484537842895649857982467429 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-170369435634510322859198119081356824974226546784585300621296695414216260016135376647614553838048963908070843726532245200315559528538453064484537842895649857982467429 : Int) * 1099511627776 ≤ (-2013845391393 : Int) * 93017654830094802807669993988523341094899354451681643347228127841009196738780643923177347249618506897737949849029704674754924082022796873826304000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogUp - q11EdgeEndpointPi082P00LogDown) / q11EdgeEndpointPi082P00LogDown)) + ((q11EdgeEndpointPi082P00LogK : Rat) * L2.lo))) = N3.frac (-2013845391393) 1099511627776 := root129_rup_cert (-2013845391393 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082P00LogPositive.lo = N3.frac (-2013845391401) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082P00LogPositive.hi = N3.frac (-2013845391393) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-2013845391401 : Int) * 1099511627776 = (-2013845391401 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-2013845391393 : Int) * 1099511627776 = (-2013845391393 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P00LogY * q11EdgeEndpointPi082P00LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P00LogY ^ 2))))) + ((q11EdgeEndpointPi082P00LogUp - q11EdgeEndpointPi082P00LogDown) / q11EdgeEndpointPi082P00LogDown)) + ((q11EdgeEndpointPi082P00LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082P00LogValue : QI := ⟨((-2013845391401 : Rat) / 1099511627776), ((-2013845391393 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P00LogValue_exact : logI q11EdgeEndpointPi082P00LogArgument = q11EdgeEndpointPi082P00LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P00LogArgument q11EdgeEndpointPi082P00LogK q11EdgeEndpointPi082P00LogPositive q11EdgeEndpointPi082P00LogValue q11EdgeEndpointPi082P00LogK_exact q11EdgeEndpointPi082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00LogArgument = N3.frac (4004001) (25000000) := by simp only [q11EdgeEndpointPi082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (4004001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P00LogPositive.lo = N3.frac (-2013845391401) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P00LogPositive.hi = N3.frac (-2013845391393) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P00LogValue.lo = N3.frac (-2013845391401) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P00LogValue.hi = N3.frac (-2013845391393) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2013845391401 : Int) * 1099511627776 = (-2013845391401 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P00LogPositive.lo = q11EdgeEndpointPi082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-2013845391393 : Int) * 1099511627776 = (-2013845391393 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P00LogPositive.hi = q11EdgeEndpointPi082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P00AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P00AtanArgument = q11EdgeEndpointPi082P00AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P00AtanArgument = q11EdgeEndpointPi082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P00AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P00AtanMagnitude = q11EdgeEndpointPi082P00AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P00AtanMagnitude = q11EdgeEndpointPi082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P00AtanIndex_exact : atIdx q11EdgeEndpointPi082P00AtanReduced = q11EdgeEndpointPi082P00AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P00AtanIndex]
theorem q11EdgeEndpointPi082P00AtanRatio_exact : (q11EdgeEndpointPi082P00AtanReduced - (q11EdgeEndpointPi082P00AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P00AtanReduced * ((q11EdgeEndpointPi082P00AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P00AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P00AtanReduced - ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P00AtanReduced * ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P00AtanReduced * ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P00AtanReduced - ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P00AtanReduced * ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P00AtanReduced - ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P00AtanReduced * ((q11EdgeEndpointPi082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P00AtanDown_exact : rdn q11EdgeEndpointPi082P00AtanRatio = q11EdgeEndpointPi082P00AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P00AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P00AtanRatio) = q11EdgeEndpointPi082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P00AtanUp_exact : rup q11EdgeEndpointPi082P00AtanRatio = q11EdgeEndpointPi082P00AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P00AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P00AtanRatio) = q11EdgeEndpointPi082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P00AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P00AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P00AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P00AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P00AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P00AtanH6_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P00AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P00AtanH5_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P00AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH6)) = q11EdgeEndpointPi082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P00AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P00AtanH6 q11EdgeEndpointPi082P00AtanH5 q11EdgeEndpointPi082P00AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P00AtanH4_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P00AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH5)) = q11EdgeEndpointPi082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P00AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P00AtanH5 q11EdgeEndpointPi082P00AtanH4 q11EdgeEndpointPi082P00AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P00AtanH3_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P00AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH4)) = q11EdgeEndpointPi082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P00AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P00AtanH4 q11EdgeEndpointPi082P00AtanH3 q11EdgeEndpointPi082P00AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P00AtanH2_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P00AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH3)) = q11EdgeEndpointPi082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P00AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P00AtanH3 q11EdgeEndpointPi082P00AtanH2 q11EdgeEndpointPi082P00AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P00AtanH1_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P00AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH2)) = q11EdgeEndpointPi082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P00AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P00AtanH2 q11EdgeEndpointPi082P00AtanH1 q11EdgeEndpointPi082P00AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P00AtanH0_exact : hsum (-q11EdgeEndpointPi082P00AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P00AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P00AtanDown ^ 2)) * q11EdgeEndpointPi082P00AtanH1)) = q11EdgeEndpointPi082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P00AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P00AtanH1 q11EdgeEndpointPi082P00AtanH0 q11EdgeEndpointPi082P00AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P00AtanP0_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P00AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P00AtanP1_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P00AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00AtanP0 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00AtanP0 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = q11EdgeEndpointPi082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00AtanDown ^ 2) 0 q11EdgeEndpointPi082P00AtanP0 q11EdgeEndpointPi082P00AtanP1 q11EdgeEndpointPi082P00AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P00AtanP2_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P00AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00AtanP1 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00AtanP1 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = q11EdgeEndpointPi082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00AtanDown ^ 2) 1 q11EdgeEndpointPi082P00AtanP1 q11EdgeEndpointPi082P00AtanP2 q11EdgeEndpointPi082P00AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P00AtanP3_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P00AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00AtanP2 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00AtanP2 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = q11EdgeEndpointPi082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00AtanDown ^ 2) 2 q11EdgeEndpointPi082P00AtanP2 q11EdgeEndpointPi082P00AtanP3 q11EdgeEndpointPi082P00AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P00AtanP4_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P00AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00AtanP3 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00AtanP3 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = q11EdgeEndpointPi082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00AtanDown ^ 2) 3 q11EdgeEndpointPi082P00AtanP3 q11EdgeEndpointPi082P00AtanP4 q11EdgeEndpointPi082P00AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P00AtanP5_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P00AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00AtanP4 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00AtanP4 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = q11EdgeEndpointPi082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00AtanDown ^ 2) 4 q11EdgeEndpointPi082P00AtanP4 q11EdgeEndpointPi082P00AtanP5 q11EdgeEndpointPi082P00AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P00AtanP6_exact : (q11EdgeEndpointPi082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P00AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanDown) := pow_two q11EdgeEndpointPi082P00AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P00AtanP5 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P00AtanP5 * (q11EdgeEndpointPi082P00AtanDown ^ 2)) = q11EdgeEndpointPi082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P00AtanDown ^ 2) 5 q11EdgeEndpointPi082P00AtanP5 q11EdgeEndpointPi082P00AtanP6 q11EdgeEndpointPi082P00AtanP5_exact hBridge19
def q11EdgeEndpointPi082P00AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P00AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P00AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P00AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P00AtanSeries_exact : atser q11EdgeEndpointPi082P00AtanRatio = q11EdgeEndpointPi082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P00AtanRatio q11EdgeEndpointPi082P00AtanDown q11EdgeEndpointPi082P00AtanUp q11EdgeEndpointPi082P00AtanH0 q11EdgeEndpointPi082P00AtanP6 q11EdgeEndpointPi082P00AtanSeries
    q11EdgeEndpointPi082P00AtanDown_exact q11EdgeEndpointPi082P00AtanUp_exact q11EdgeEndpointPi082P00AtanH0_exact q11EdgeEndpointPi082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanH0) - ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanH0) + ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P00AtanUp - q11EdgeEndpointPi082P00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanH0) + ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P00AtanUp - q11EdgeEndpointPi082P00AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanH0) - ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanH0) + ((q11EdgeEndpointPi082P00AtanDown * q11EdgeEndpointPi082P00AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P00AtanUp - q11EdgeEndpointPi082P00AtanDown)) = q11EdgeEndpointPi082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P00AtanShifted_exact : atanS q11EdgeEndpointPi082P00AtanReduced = q11EdgeEndpointPi082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P00AtanReduced q11EdgeEndpointPi082P00AtanRatio q11EdgeEndpointPi082P00AtanIndex q11EdgeEndpointPi082P00AtanSeries q11EdgeEndpointPi082P00AtanShifted
    q11EdgeEndpointPi082P00AtanIndex_exact q11EdgeEndpointPi082P00AtanRatio_exact q11EdgeEndpointPi082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P00AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P00AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P00AtanSeries.lo) = q11EdgeEndpointPi082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P00AtanSeries.hi) = q11EdgeEndpointPi082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P00AtanPositive_exact : atanP q11EdgeEndpointPi082P00AtanMagnitude = q11EdgeEndpointPi082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P00AtanMagnitude q11EdgeEndpointPi082P00AtanReduced q11EdgeEndpointPi082P00AtanShifted q11EdgeEndpointPi082P00AtanPositive
    q11EdgeEndpointPi082P00AtanReduced_exact q11EdgeEndpointPi082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P00AtanShifted.lo = q11EdgeEndpointPi082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P00AtanShifted.hi = q11EdgeEndpointPi082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P00AtanValue_exact : atanI q11EdgeEndpointPi082P00AtanArgument = q11EdgeEndpointPi082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P00AtanArgument q11EdgeEndpointPi082P00AtanMagnitude q11EdgeEndpointPi082P00AtanPositive q11EdgeEndpointPi082P00AtanValue
    q11EdgeEndpointPi082P00AtanMagnitude_exact q11EdgeEndpointPi082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P00AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P00AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P00AtanPositive.lo) = q11EdgeEndpointPi082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P00AtanPositive.hi) = q11EdgeEndpointPi082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P00 : EV := ⟨⟨((842995016253 : Rat) / 1099511627776), ((13171797129 : Rat) / 17179869184)⟩, ⟨((-2013845391401 : Rat) / 2199023255552), ((-2013845391393 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P00AtU_exact : edge q11EdgeEndpointPi082P00U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P00 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P00U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P00LogArgument q11EdgeEndpointPi082P00AtanArgument q11EdgeEndpointPi082P00LogValue q11EdgeEndpointPi082P00AtanValue q11EdgeEndpointPi082P00
    q11EdgeEndpointPi082P00LogArgument_exact q11EdgeEndpointPi082P00AtanArgument_exact q11EdgeEndpointPi082P00LogValue_exact q11EdgeEndpointPi082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P00U = N3.frac (-2001) (5000) := by simp only [q11EdgeEndpointPi082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-2001 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P00LogValue.lo = N3.frac (-2013845391401) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P00LogValue.hi = N3.frac (-2013845391393) (1099511627776) := by simp only [q11EdgeEndpointPi082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2013845391401 : Int) * (2199023255552 : Int) = (-2013845391401 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) = N3.frac (-2013845391401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-2013845391393 : Int) * (2199023255552 : Int) = (-2013845391393 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) = N3.frac (-2013845391393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2013845391393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4212868646945 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) - (1 : Rat)) = N3.frac (-4212868646945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2001 : Int) * (-4212868646945 : Int) * (2199023255552000 : Int) = (1685990032507389 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) - (1 : Rat))) = N3.frac (1685990032507389) (2199023255552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199023255552000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2199023255552000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1685990032507389 : Int) * 1 + (0 : Int) * 2199023255552000) * (2199023255552000 : Int) = (1685990032507389 : Int) * 2199023255552000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.lo)) = N3.frac (1685990032507389) (2199023255552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2013845391401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4212868646953 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) - (1 : Rat)) = N3.frac (-4212868646953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2001 : Int) * (-4212868646953 : Int) * (10995116277760000 : Int) = (8429950162552953 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) - (1 : Rat))) = N3.frac (8429950162552953) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((8429950162552953 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (8429950162552953 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.hi)) = N3.frac (8429950162552953) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199023255552000 : Nat) := by decide +kernel
  have hInt79 : (842995016253 : Int) * 2199023255552000 ≤ (1685990032507389 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1685990032507389 : Int) * 1099511627776 < ((842995016253 : Int)+1) * 2199023255552000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.lo))) = N3.frac (842995016253) 1099511627776 := root129_rdn_cert (842995016253 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((842995016256 : Int)-1) * 10995116277760000 < (8429950162552953 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (8429950162552953 : Int) * 1099511627776 ≤ (842995016256 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.hi))) = N3.frac (842995016256) 1099511627776 := root129_rup_cert (842995016256 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P00.g.lo = N3.frac (842995016253) (1099511627776) := by simp only [q11EdgeEndpointPi082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (842995016253 : Int) * 1099511627776 = (842995016253 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.lo))) = q11EdgeEndpointPi082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P00.g.hi = N3.frac (13171797129) (17179869184) := by simp only [q11EdgeEndpointPi082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (842995016256 : Int) * 17179869184 = (13171797129 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P00AtanValue.hi))) = q11EdgeEndpointPi082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P00.l.lo = N3.frac (-2013845391401) (2199023255552) := by simp only [q11EdgeEndpointPi082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2013845391401 : Int) * 2199023255552 = (-2013845391401 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.lo) = q11EdgeEndpointPi082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P00.l.hi = N3.frac (-2013845391393) (2199023255552) := by simp only [q11EdgeEndpointPi082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2013845391393 : Int) * 2199023255552 = (-2013845391393 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P00LogValue.hi) = q11EdgeEndpointPi082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P00.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P00AtanValue.lo = q11EdgeEndpointPi082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P00.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P00AtanValue.hi = q11EdgeEndpointPi082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P00_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 0) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P00 := by
  rw [q11EdgeEndpointPi082P00U_exact]
  exact q11EdgeEndpointPi082P00AtU_exact

end Li2Lean.P0.Q11Data
end
