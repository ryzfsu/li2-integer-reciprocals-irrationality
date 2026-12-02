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

def q11EdgeEndpointPi082P01U : Rat := ((-1313 : Rat) / 2500)
def q11EdgeEndpointPi082P01LogArgument : Rat := ((1723969 : Rat) / 6250000)
def q11EdgeEndpointPi082P01AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P01U_exact : q11EdgeEndpointPi082X - pinnedEdge 1 = q11EdgeEndpointPi082P01U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (12 : Int) * 5000) * (2500 : Int) = (-1313 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 1) = N3.frac (-1313) (2500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P01U = N3.frac (-1313) (2500) := by simp only [q11EdgeEndpointPi082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1313 : Int) * 2500 = (-1313 : Int) * 2500 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 1) = q11EdgeEndpointPi082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P01LogArgument_exact : q11EdgeEndpointPi082P01U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P01LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P01U = N3.frac (-1313) (2500) := by simp only [q11EdgeEndpointPi082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1313 : Int) * (-1313 : Int) * (6250000 : Int) = (1723969 : Int) * 2500 * 2500 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01U * q11EdgeEndpointPi082P01U) = N3.frac (1723969) (6250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01U ^ 2) = (q11EdgeEndpointPi082P01U * q11EdgeEndpointPi082P01U) := pow_two q11EdgeEndpointPi082P01U
  have hBridge8 : (q11EdgeEndpointPi082P01U ^ 2) = N3.frac (1723969) (6250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpointPi082Y ^ 2) = (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) := pow_two q11EdgeEndpointPi082Y
  have hBridge16 : (q11EdgeEndpointPi082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1723969 : Int) * 1 + (0 : Int) * 6250000) * (6250000 : Int) = (1723969 : Int) * 6250000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P01U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (1723969) (6250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P01LogArgument = N3.frac (1723969) (6250000) := by simp only [q11EdgeEndpointPi082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1723969 : Int) * 6250000 = (1723969 : Int) * 6250000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P01U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P01AtanArgument_exact : q11EdgeEndpointPi082P01U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P01AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P01U = N3.frac (-1313) (2500) := by simp only [q11EdgeEndpointPi082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P01U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P01U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P01U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P01AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P01LogK : Int := -2
def q11EdgeEndpointPi082P01LogDown : Rat := ((75820958457 : Rat) / 68719476736)
def q11EdgeEndpointPi082P01LogUp : Rat := ((1213135335313 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P01LogY : Rat := ((7101481721 : Rat) / 144540435193)
theorem q11EdgeEndpointPi082P01LogK_exact : logRed q11EdgeEndpointPi082P01LogArgument = q11EdgeEndpointPi082P01LogK := by
  have hBridge1 : q11EdgeEndpointPi082P01LogArgument = N3.frac (1723969) (6250000) := by simp only [q11EdgeEndpointPi082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1317871 : Int) * 1723969 + (363515 : Int) * 6250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P01LogArgument.num = (1723969 : Int) ∧ q11EdgeEndpointPi082P01LogArgument.den = (6250000 : Nat) := N3.canonical hInt2 (-1317871) (363515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 20 ≤ 1723969 := by decide +kernel
  have hInt6 : (1723969 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1723969 = 20 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 22 ≤ 6250000 := by decide +kernel
  have hInt9 : (6250000 : Nat) < 2 ^ (22 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6250000 = 22 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1723969 : Int) * 4 * (1562500 : Int) = (1723969 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P01LogArgument / pow2z (-2 : Int)) = N3.frac (1723969) (1562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (1562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (1723969 : Int) * 3 ≤ (4 : Int) * 1562500 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P01LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (1562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 1562500 ≤ (1723969 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P01LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (20 : Int) - 22 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P01LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1723969 : Int) - (Nat.log2 6250000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpointPi082P01LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeEndpointPi082P01LogDown_exact : rdn (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK) = q11EdgeEndpointPi082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpointPi082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeEndpointPi082P01LogK]
  have hBridge9 : pow2z q11EdgeEndpointPi082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpointPi082P01LogArgument = N3.frac (1723969) (6250000) := by simp only [q11EdgeEndpointPi082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1723969 : Int) * 4 * (1562500 : Int) = (1723969 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK) = N3.frac (1723969) (1562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1562500 : Nat) := by decide +kernel
  have hInt18 : (1213135335312 : Int) * 1562500 ≤ (1723969 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (1723969 : Int) * 1099511627776 < ((1213135335312 : Int)+1) * 1562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK)) = N3.frac (1213135335312) 1099511627776 := root129_rdn_cert (1213135335312 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpointPi082P01LogDown = N3.frac (75820958457) (68719476736) := by simp only [q11EdgeEndpointPi082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1213135335312 : Int) * 68719476736 = (75820958457 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK)) = q11EdgeEndpointPi082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpointPi082P01LogUp_exact : rup (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK) = q11EdgeEndpointPi082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeEndpointPi082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeEndpointPi082P01LogK]
  have hBridge16 : pow2z q11EdgeEndpointPi082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpointPi082P01LogArgument = N3.frac (1723969) (6250000) := by simp only [q11EdgeEndpointPi082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (6250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1723969 : Int) * 4 * (1562500 : Int) = (1723969 : Int) * 6250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK) = N3.frac (1723969) (1562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1562500 : Nat) := by decide +kernel
  have hInt25 : ((1213135335313 : Int)-1) * 1562500 < (1723969 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (1723969 : Int) * 1099511627776 ≤ (1213135335313 : Int) * 1562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK)) = N3.frac (1213135335313) 1099511627776 := root129_rup_cert (1213135335313 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpointPi082P01LogUp = N3.frac (1213135335313) (1099511627776) := by simp only [q11EdgeEndpointPi082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1213135335313 : Int) * 1099511627776 = (1213135335313 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpointPi082P01LogArgument / pow2z q11EdgeEndpointPi082P01LogK)) = q11EdgeEndpointPi082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpointPi082P01LogY_exact : logCoordinate q11EdgeEndpointPi082P01LogDown = q11EdgeEndpointPi082P01LogY := by
  have hBridge1 : q11EdgeEndpointPi082P01LogDown = N3.frac (75820958457) (68719476736) := by simp only [q11EdgeEndpointPi082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((75820958457 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (7101481721 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P01LogDown - (1 : Rat)) = N3.frac (7101481721) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((75820958457 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (144540435193 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P01LogDown + (1 : Rat)) = N3.frac (144540435193) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7101481721 : Int) * 68719476736 * (144540435193 : Int) = (7101481721 : Int) * 68719476736 * (144540435193 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P01LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P01LogDown + (1 : Rat))) = N3.frac (7101481721) (144540435193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P01LogDown = ((q11EdgeEndpointPi082P01LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P01LogDown = N3.frac (7101481721) (144540435193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7101481721 : Int) * 144540435193 = (7101481721 : Int) * 144540435193 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P01LogDown = q11EdgeEndpointPi082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P01LogH0 : Rat := ((1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876 : Rat) / 1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255)
def q11EdgeEndpointPi082P01LogH1 : Rat := ((31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581 : Rat) / 94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495)
def q11EdgeEndpointPi082P01LogH2 : Rat := ((904317469615610174865291338709543301107288670332037576601277849628576 : Rat) / 4513789966937503978798834832789213470420251105521420466620044743228255)
def q11EdgeEndpointPi082P01LogH3 : Rat := ((6184588486248606514974357948105639082695216185 : Rat) / 43210831808143508257563884452854311704050132099)
def q11EdgeEndpointPi082P01LogH4 : Rat := ((230265190847303436516308 : Rat) / 2068301803172401461777651)
def q11EdgeEndpointPi082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P01LogP1 : Rat := ((50431042633697121841 : Rat) / 20891937405781832947249)
def q11EdgeEndpointPi082P01LogP2 : Rat := ((2543290061121776735257218873567199229281 : Rat) / 436473048567106144015796812655094057616668001)
def q11EdgeEndpointPi082P01LogP3 : Rat := ((128260769502290481390070574756753143151955965100803151826321 : Rat) / 9118767609974755512724918854119623172566163849538223164888979279249)
def q11EdgeEndpointPi082P01LogP4 : Rat := ((6468324335000810841896255652540053605147399151673891977435969806322960407776961 : Rat) / 190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001)
def q11EdgeEndpointPi082P01LogP5 : Rat := ((326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201 : Rat) / 3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249)
def q11EdgeEndpointPi082P01LogP6 : Rat := ((16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041 : Rat) / 83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001)
theorem q11EdgeEndpointPi082P01LogH6_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 6 0 = q11EdgeEndpointPi082P01LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P01LogH5_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 5 1 = q11EdgeEndpointPi082P01LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50431042633697121841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20891937405781832947249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH6)) = q11EdgeEndpointPi082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 5 0 q11EdgeEndpointPi082P01LogH6 q11EdgeEndpointPi082P01LogH5 q11EdgeEndpointPi082P01LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P01LogH4_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 4 2 = q11EdgeEndpointPi082P01LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH4 = N3.frac (230265190847303436516308) (2068301803172401461777651) := by simp only [q11EdgeEndpointPi082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (229811311463600162419739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50431042633697121841 : Int) * (1 : Int) * (229811311463600162419739 : Int) = (50431042633697121841 : Int) * 20891937405781832947249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH5) = N3.frac (50431042633697121841) (229811311463600162419739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (229811311463600162419739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2068301803172401461777651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 229811311463600162419739 + (50431042633697121841 : Int) * 9) * (2068301803172401461777651 : Int) = (230265190847303436516308 : Int) * 9 * 229811311463600162419739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH5)) = N3.frac (230265190847303436516308) (2068301803172401461777651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2068301803172401461777651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2068301803172401461777651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (230265190847303436516308 : Int) * 2068301803172401461777651 = (230265190847303436516308 : Int) * 2068301803172401461777651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH5)) = q11EdgeEndpointPi082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 4 1 q11EdgeEndpointPi082P01LogH5 q11EdgeEndpointPi082P01LogH4 q11EdgeEndpointPi082P01LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P01LogH3_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 3 3 = q11EdgeEndpointPi082P01LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH3 = N3.frac (6184588486248606514974357948105639082695216185) (43210831808143508257563884452854311704050132099) := by simp only [q11EdgeEndpointPi082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P01LogH4 = N3.frac (230265190847303436516308) (2068301803172401461777651) := by simp only [q11EdgeEndpointPi082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2068301803172401461777651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43210831808143508257563884452854311704050132099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50431042633697121841 : Int) * (230265190847303436516308 : Int) * (43210831808143508257563884452854311704050132099 : Int) = (11612513656676763893803026269308839259483028 : Int) * 20891937405781832947249 * 2068301803172401461777651 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH4) = N3.frac (11612513656676763893803026269308839259483028) (43210831808143508257563884452854311704050132099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43210831808143508257563884452854311704050132099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43210831808143508257563884452854311704050132099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43210831808143508257563884452854311704050132099 + (11612513656676763893803026269308839259483028 : Int) * 7) * (43210831808143508257563884452854311704050132099 : Int) = (6184588486248606514974357948105639082695216185 : Int) * 7 * 43210831808143508257563884452854311704050132099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH4)) = N3.frac (6184588486248606514974357948105639082695216185) (43210831808143508257563884452854311704050132099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43210831808143508257563884452854311704050132099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43210831808143508257563884452854311704050132099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6184588486248606514974357948105639082695216185 : Int) * 43210831808143508257563884452854311704050132099 = (6184588486248606514974357948105639082695216185 : Int) * 43210831808143508257563884452854311704050132099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH4)) = q11EdgeEndpointPi082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 3 2 q11EdgeEndpointPi082P01LogH4 q11EdgeEndpointPi082P01LogH3 q11EdgeEndpointPi082P01LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P01LogH2_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 2 4 = q11EdgeEndpointPi082P01LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH2 = N3.frac (904317469615610174865291338709543301107288670332037576601277849628576) (4513789966937503978798834832789213470420251105521420466620044743228255) := by simp only [q11EdgeEndpointPi082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P01LogH3 = N3.frac (6184588486248606514974357948105639082695216185) (43210831808143508257563884452854311704050132099) := by simp only [q11EdgeEndpointPi082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43210831808143508257563884452854311704050132099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (902757993387500795759766966557842694084050221104284093324008948645651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50431042633697121841 : Int) * (6184588486248606514974357948105639082695216185 : Int) * (902757993387500795759766966557842694084050221104284093324008948645651 : Int) = (311895245621875821104874430340121404647689845550696655453780196585 : Int) * 20891937405781832947249 * 43210831808143508257563884452854311704050132099 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH3) = N3.frac (311895245621875821104874430340121404647689845550696655453780196585) (902757993387500795759766966557842694084050221104284093324008948645651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (902757993387500795759766966557842694084050221104284093324008948645651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4513789966937503978798834832789213470420251105521420466620044743228255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 902757993387500795759766966557842694084050221104284093324008948645651 + (311895245621875821104874430340121404647689845550696655453780196585 : Int) * 5) * (4513789966937503978798834832789213470420251105521420466620044743228255 : Int) = (904317469615610174865291338709543301107288670332037576601277849628576 : Int) * 5 * 902757993387500795759766966557842694084050221104284093324008948645651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH3)) = N3.frac (904317469615610174865291338709543301107288670332037576601277849628576) (4513789966937503978798834832789213470420251105521420466620044743228255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4513789966937503978798834832789213470420251105521420466620044743228255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4513789966937503978798834832789213470420251105521420466620044743228255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (904317469615610174865291338709543301107288670332037576601277849628576 : Int) * 4513789966937503978798834832789213470420251105521420466620044743228255 = (904317469615610174865291338709543301107288670332037576601277849628576 : Int) * 4513789966937503978798834832789213470420251105521420466620044743228255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH3)) = q11EdgeEndpointPi082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 2 3 q11EdgeEndpointPi082P01LogH3 q11EdgeEndpointPi082P01LogH2 q11EdgeEndpointPi082P01LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P01LogH1_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 1 5 = q11EdgeEndpointPi082P01LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH1 = N3.frac (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581) (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495) := by simp only [q11EdgeEndpointPi082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P01LogH2 = N3.frac (904317469615610174865291338709543301107288670332037576601277849628576) (4513789966937503978798834832789213470420251105521420466620044743228255) := by simp only [q11EdgeEndpointPi082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4513789966937503978798834832789213470420251105521420466620044743228255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50431042633697121841 : Int) * (904317469615610174865291338709543301107288670332037576601277849628576 : Int) * (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) = (45605672864581938310206988261867045247143782430889999707717358593578740808566202067328416 : Int) * 20891937405781832947249 * 4513789966937503978798834832789213470420251105521420466620044743228255 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH2) = N3.frac (45605672864581938310206988261867045247143782430889999707717358593578740808566202067328416) (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 + (45605672864581938310206988261867045247143782430889999707717358593578740808566202067328416 : Int) * 3) * (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) = (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581 : Int) * 3 * 94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH2)) = N3.frac (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581) (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581 : Int) * 94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 = (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581 : Int) * 94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH2)) = q11EdgeEndpointPi082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 1 4 q11EdgeEndpointPi082P01LogH2 q11EdgeEndpointPi082P01LogH1 q11EdgeEndpointPi082P01LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P01LogH0_exact : hsum (q11EdgeEndpointPi082P01LogY ^ 2) 0 6 = q11EdgeEndpointPi082P01LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge8 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P01LogH0 = N3.frac (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876) (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255) := by simp only [q11EdgeEndpointPi082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P01LogH1 = N3.frac (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581) (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495) := by simp only [q11EdgeEndpointPi082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50431042633697121841 : Int) * (31479544823566042733349346793562482522383629786327837559626493809974411905620789882527768581 : Int) * (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) = (1587546267086638642417887138924208574768521935300122256189129687636245936088649293087431642405550845539808677621 : Int) * 20891937405781832947249 * 94301817452104382385117419415901846431409458011690842679756329354142499494436671041381320495 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH1) = N3.frac (1587546267086638642417887138924208574768521935300122256189129687636245936088649293087431642405550845539808677621) (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 + (1587546267086638642417887138924208574768521935300122256189129687636245936088649293087431642405550845539808677621 : Int) * 1) * (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) = (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876 : Int) * 1 * 1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH1)) = N3.frac (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876) (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876 : Int) * 1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 = (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876 : Int) * 1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P01LogY ^ 2) * q11EdgeEndpointPi082P01LogH1)) = q11EdgeEndpointPi082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 0 5 q11EdgeEndpointPi082P01LogH1 q11EdgeEndpointPi082P01LogH0 q11EdgeEndpointPi082P01LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P01LogP0_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P01LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P01LogP1_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P01LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP1 = N3.frac (50431042633697121841) (20891937405781832947249) := by simp only [q11EdgeEndpointPi082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge10 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (50431042633697121841 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 1 * 20891937405781832947249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01LogP0 * (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50431042633697121841 : Int) * 20891937405781832947249 = (50431042633697121841 : Int) * 20891937405781832947249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01LogP0 * (q11EdgeEndpointPi082P01LogY ^ 2)) = q11EdgeEndpointPi082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 0 q11EdgeEndpointPi082P01LogP0 q11EdgeEndpointPi082P01LogP1 q11EdgeEndpointPi082P01LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P01LogP2_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P01LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP2 = N3.frac (2543290061121776735257218873567199229281) (436473048567106144015796812655094057616668001) := by simp only [q11EdgeEndpointPi082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01LogP1 = N3.frac (50431042633697121841) (20891937405781832947249) := by simp only [q11EdgeEndpointPi082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge10 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge9.trans hBridge8
  have hInt11 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (436473048567106144015796812655094057616668001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50431042633697121841 : Int) * (50431042633697121841 : Int) * (436473048567106144015796812655094057616668001 : Int) = (2543290061121776735257218873567199229281 : Int) * 20891937405781832947249 * 20891937405781832947249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01LogP1 * (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (2543290061121776735257218873567199229281) (436473048567106144015796812655094057616668001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436473048567106144015796812655094057616668001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (436473048567106144015796812655094057616668001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2543290061121776735257218873567199229281 : Int) * 436473048567106144015796812655094057616668001 = (2543290061121776735257218873567199229281 : Int) * 436473048567106144015796812655094057616668001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01LogP1 * (q11EdgeEndpointPi082P01LogY ^ 2)) = q11EdgeEndpointPi082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 1 q11EdgeEndpointPi082P01LogP1 q11EdgeEndpointPi082P01LogP2 q11EdgeEndpointPi082P01LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P01LogP3_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P01LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP3 = N3.frac (128260769502290481390070574756753143151955965100803151826321) (9118767609974755512724918854119623172566163849538223164888979279249) := by simp only [q11EdgeEndpointPi082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01LogP2 = N3.frac (2543290061121776735257218873567199229281) (436473048567106144015796812655094057616668001) := by simp only [q11EdgeEndpointPi082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge10 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge9.trans hBridge8
  have hInt11 : (436473048567106144015796812655094057616668001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9118767609974755512724918854119623172566163849538223164888979279249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2543290061121776735257218873567199229281 : Int) * (50431042633697121841 : Int) * (9118767609974755512724918854119623172566163849538223164888979279249 : Int) = (128260769502290481390070574756753143151955965100803151826321 : Int) * 436473048567106144015796812655094057616668001 * 20891937405781832947249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01LogP2 * (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (128260769502290481390070574756753143151955965100803151826321) (9118767609974755512724918854119623172566163849538223164888979279249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9118767609974755512724918854119623172566163849538223164888979279249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9118767609974755512724918854119623172566163849538223164888979279249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (128260769502290481390070574756753143151955965100803151826321 : Int) * 9118767609974755512724918854119623172566163849538223164888979279249 = (128260769502290481390070574756753143151955965100803151826321 : Int) * 9118767609974755512724918854119623172566163849538223164888979279249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01LogP2 * (q11EdgeEndpointPi082P01LogY ^ 2)) = q11EdgeEndpointPi082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 2 q11EdgeEndpointPi082P01LogP2 q11EdgeEndpointPi082P01LogP3 q11EdgeEndpointPi082P01LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P01LogP4_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P01LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP4 = N3.frac (6468324335000810841896255652540053605147399151673891977435969806322960407776961) (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001) := by simp only [q11EdgeEndpointPi082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01LogP3 = N3.frac (128260769502290481390070574756753143151955965100803151826321) (9118767609974755512724918854119623172566163849538223164888979279249) := by simp only [q11EdgeEndpointPi082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge10 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge9.trans hBridge8
  have hInt11 : (9118767609974755512724918854119623172566163849538223164888979279249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (128260769502290481390070574756753143151955965100803151826321 : Int) * (50431042633697121841 : Int) * (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 : Int) = (6468324335000810841896255652540053605147399151673891977435969806322960407776961 : Int) * 9118767609974755512724918854119623172566163849538223164888979279249 * 20891937405781832947249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01LogP3 * (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (6468324335000810841896255652540053605147399151673891977435969806322960407776961) (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6468324335000810841896255652540053605147399151673891977435969806322960407776961 : Int) * 190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 = (6468324335000810841896255652540053605147399151673891977435969806322960407776961 : Int) * 190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01LogP3 * (q11EdgeEndpointPi082P01LogY ^ 2)) = q11EdgeEndpointPi082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 3 q11EdgeEndpointPi082P01LogP3 q11EdgeEndpointPi082P01LogP4 q11EdgeEndpointPi082P01LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P01LogP5_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P01LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP5 = N3.frac (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201) (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249) := by simp only [q11EdgeEndpointPi082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01LogP4 = N3.frac (6468324335000810841896255652540053605147399151673891977435969806322960407776961) (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001) := by simp only [q11EdgeEndpointPi082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge10 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge9.trans hBridge8
  have hInt11 : (190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6468324335000810841896255652540053605147399151673891977435969806322960407776961 : Int) * (50431042633697121841 : Int) * (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 : Int) = (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201 : Int) * 190508722125463398757812968516973427134160521235739076120719857281095958574619537457336001 * 20891937405781832947249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01LogP4 * (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201) (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201 : Int) * 3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 = (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201 : Int) * 3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01LogP4 * (q11EdgeEndpointPi082P01LogY ^ 2)) = q11EdgeEndpointPi082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 4 q11EdgeEndpointPi082P01LogP4 q11EdgeEndpointPi082P01LogP5 q11EdgeEndpointPi082P01LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P01LogP6_exact : (q11EdgeEndpointPi082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P01LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P01LogP6 = N3.frac (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041) (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001) := by simp only [q11EdgeEndpointPi082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01LogP5 = N3.frac (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201) (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249) := by simp only [q11EdgeEndpointPi082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge10 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge9.trans hBridge8
  have hInt11 : (3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (326204340307006475825839557366910155772799213362593121600086809137319263022375260546217898769705201 : Int) * (50431042633697121841 : Int) * (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 : Int) = (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041 : Int) * 3980096297900665879162775117554541958476349130096950895271809415251409020072982303393894197004143562257901611249 * 20891937405781832947249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01LogP5 * (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041) (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041 : Int) * 83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 = (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041 : Int) * 83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01LogP5 * (q11EdgeEndpointPi082P01LogY ^ 2)) = q11EdgeEndpointPi082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01LogY ^ 2) 5 q11EdgeEndpointPi082P01LogP5 q11EdgeEndpointPi082P01LogP6 q11EdgeEndpointPi082P01LogP5_exact hBridge19
def q11EdgeEndpointPi082P01LogPositive : QI := ⟨((-708059250151 : Rat) / 549755813888), ((-354029625075 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082P01LogPositive_exact : logPos q11EdgeEndpointPi082P01LogArgument q11EdgeEndpointPi082P01LogK = q11EdgeEndpointPi082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P01LogArgument q11EdgeEndpointPi082P01LogK q11EdgeEndpointPi082P01LogDown q11EdgeEndpointPi082P01LogUp q11EdgeEndpointPi082P01LogY q11EdgeEndpointPi082P01LogH0 q11EdgeEndpointPi082P01LogP6 q11EdgeEndpointPi082P01LogPositive
    q11EdgeEndpointPi082P01LogDown_exact q11EdgeEndpointPi082P01LogUp_exact q11EdgeEndpointPi082P01LogY_exact q11EdgeEndpointPi082P01LogH0_exact q11EdgeEndpointPi082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01LogDown = N3.frac (75820958457) (68719476736) := by simp only [q11EdgeEndpointPi082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P01LogUp = N3.frac (1213135335313) (1099511627776) := by simp only [q11EdgeEndpointPi082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P01LogY = N3.frac (7101481721) (144540435193) := by simp only [q11EdgeEndpointPi082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P01LogH0 = N3.frac (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876) (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255) := by simp only [q11EdgeEndpointPi082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P01LogP6 = N3.frac (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041) (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001) := by simp only [q11EdgeEndpointPi082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (75820958457 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (144540435193 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 144540435193 ≤ (7101481721 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7101481721 : Int) * (1971735213727916248827991570328422478020561341333290815415734790237083710872214889473065059159456614163201106245876 : Int) * (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) = (14002241578940825508470869809829378194428540627637606494452025628652419229105883004377006839464664769772522366852067345632596 : Int) * 144540435193 * 1970147667460829610185573683189498269445792819397990693159545660549447464936126240179977627517051063317661297568255 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0) = N3.frac (14002241578940825508470869809829378194428540627637606494452025628652419229105883004377006839464664769772522366852067345632596) (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (14002241578940825508470869809829378194428540627637606494452025628652419229105883004377006839464664769772522366852067345632596 : Int) * (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) = (28004483157881651016941739619658756388857081255275212988904051257304838458211766008754013678929329539545044733704134691265192 : Int) * 1 * 284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) = N3.frac (28004483157881651016941739619658756388857081255275212988904051257304838458211766008754013678929329539545044733704134691265192) (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12018815097766416629041226364263910917919989868932817013470683951445029283998533198838153928439222932147812442208217656554788115106542180027207193 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7101481721 : Int) * (16450824993319688061237009460215126556860953711111727568189213765568871086959170823973719185587515327650322757748395041 : Int) * (12018815097766416629041226364263910917919989868932817013470683951445029283998533198838153928439222932147812442208217656554788115106542180027207193 : Int) = (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * 144540435193 * 83151922724724714874210503057786451436701465175813496303222549212080877479488171218641599378342774823720828716407956806606071522004001 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) = N3.frac (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561) (12018815097766416629041226364263910917919989868932817013470683951445029283998533198838153928439222932147812442208217656554788115106542180027207193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (144540435193 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (7101481721 : Int) * (7101481721 : Int) * (20891937405781832947249 : Int) = (50431042633697121841 : Int) * 144540435193 * 144540435193 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) = N3.frac (50431042633697121841) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082P01LogY ^ 2) = (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogY) := pow_two q11EdgeEndpointPi082P01LogY
  have hBridge38 : (q11EdgeEndpointPi082P01LogY ^ 2) = N3.frac (50431042633697121841) (20891937405781832947249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 20891937405781832947249 - (50431042633697121841 : Int) * 1) * (20891937405781832947249 : Int) = (20841506363148135825408 : Int) * 1 * 20891937405781832947249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2)) = N3.frac (20841506363148135825408) (20891937405781832947249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (12018815097766416629041226364263910917919989868932817013470683951445029283998533198838153928439222932147812442208217656554788115106542180027207193 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20891937405781832947249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11989802882918681300343414499350835035893596281003657514105903560474057562271294629415425469114553120758085233035337626959240297647862386320736256 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (20841506363148135825408 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * 20891937405781832947249 * (11989802882918681300343414499350835035893596281003657514105903560474057562271294629415425469114553120758085233035337626959240297647862386320736256 : Int) = (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * 12018815097766416629041226364263910917919989868932817013470683951445029283998533198838153928439222932147812442208217656554788115106542180027207193 * (20841506363148135825408 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))) = N3.frac (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561) (11989802882918681300343414499350835035893596281003657514105903560474057562271294629415425469114553120758085233035337626959240297647862386320736256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (11989802882918681300343414499350835035893596281003657514105903560474057562271294629415425469114553120758085233035337626959240297647862386320736256 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * (5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 : Int) = (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * 1 * 11989802882918681300343414499350835035893596281003657514105903560474057562271294629415425469114553120758085233035337626959240297647862386320736256 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2)))) = N3.frac (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561) (5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeEndpointPi082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeEndpointPi082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeEndpointPi082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeEndpointPi082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1213135335313 : Int) * 68719476736 - (75820958457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082P01LogUp - q11EdgeEndpointPi082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1213135335312 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (75820958457 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1213135335312 : Int) = (1 : Int) * 1099511627776 * (75820958457 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082P01LogUp - q11EdgeEndpointPi082P01LogDown) / q11EdgeEndpointPi082P01LogDown) = N3.frac (1) (1213135335312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((28004483157881651016941739619658756388857081255275212988904051257304838458211766008754013678929329539545044733704134691265192 : Int) * 5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 - (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * 284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215) * (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) = (97275935655277519140212210710360813470641918337134087405447888699955635041769304002327528854177540871249400307212604640150678446106092787279915491 : Int) * 284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 * 5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) = N3.frac (97275935655277519140212210710360813470641918337134087405447888699955635041769304002327528854177540871249400307212604640150678446106092787279915491) (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((97275935655277519140212210710360813470641918337134087405447888699955635041769304002327528854177540871249400307212604640150678446106092787279915491 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120) * (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 : Int) = (-121497082220638227509964973974113582084590588526058519363946917547453986607760733234794314901890476379996057580515819175415917999506026827379652398585614006057357 : Int) * 989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogK : Rat) * L2.hi)) = N3.frac (-121497082220638227509964973974113582084590588526058519363946917547453986607760733234794314901890476379996057580515819175415917999506026827379652398585614006057357) (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((28004483157881651016941739619658756388857081255275212988904051257304838458211766008754013678929329539545044733704134691265192 : Int) * 5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 + (116825232985429711876296551330421797971249729918087047914227482625548917190645953079765875380836746745116092943900538500748545561 : Int) * 284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215) * (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) = (97275935655277557692539095902165732648503857376327417917858761668681446736838570433470201767342057193988275983339030528461349933283798034299950621 : Int) * 284766001249262157137043365658577988153015269038700027059044457957971788077558294703200808926318212719938162353488650321598215 * 5994901441459340650171707249675417517946798140501828757052951780237028781135647314707712734557276560379042616517668813479620148823931193160368128 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) = N3.frac (97275935655277557692539095902165732648503857376327417917858761668681446736838570433470201767342057193988275983339030528461349933283798034299950621) (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1213135335312 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((97275935655277557692539095902165732648503857376327417917858761668681446736838570433470201767342057193988275983339030528461349933283798034299950621 : Int) * 1213135335312 + (1 : Int) * 989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120) * (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) = (97275935656092931467457946641521742145595432016982535267398666985063387408798260948326038825531242194561130381553234271428398029709427511551268381 : Int) * 989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 * 1213135335312 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogUp - q11EdgeEndpointPi082P01LogDown) / q11EdgeEndpointPi082P01LogDown)) = N3.frac (97275935656092931467457946641521742145595432016982535267398666985063387408798260948326038825531242194561130381553234271428398029709427511551268381) (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((97275935656092931467457946641521742145595432016982535267398666985063387408798260948326038825531242194561130381553234271428398029709427511551268381 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120) * (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 : Int) = (-121497082220560463730398776253887054766636508223606304584772759291736389041455913075504313083316671053804606004593374746380463855309119265818103446567648947373683 : Int) * 989158737840791207278331696196443890461221693182801744913737043739109748887381806926772601201950632462542031725415354224137324555948646871460741120 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogUp - q11EdgeEndpointPi082P01LogDown) / q11EdgeEndpointPi082P01LogDown)) + ((q11EdgeEndpointPi082P01LogK : Rat) * L2.lo)) = N3.frac (-121497082220560463730398776253887054766636508223606304584772759291736389041455913075504313083316671053804606004593374746380463855309119265818103446567648947373683) (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1416118500302 : Int) * 94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 ≤ (-121497082220638227509964973974113582084590588526058519363946917547453986607760733234794314901890476379996057580515819175415917999506026827379652398585614006057357 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-121497082220638227509964973974113582084590588526058519363946917547453986607760733234794314901890476379996057580515819175415917999506026827379652398585614006057357 : Int) * 1099511627776 < ((-1416118500302 : Int)+1) * 94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogK : Rat) * L2.hi))) = N3.frac (-1416118500302) 1099511627776 := root129_rdn_cert (-1416118500302 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1416118500300 : Int)-1) * 94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 < (-121497082220560463730398776253887054766636508223606304584772759291736389041455913075504313083316671053804606004593374746380463855309119265818103446567648947373683 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-121497082220560463730398776253887054766636508223606304584772759291736389041455913075504313083316671053804606004593374746380463855309119265818103446567648947373683 : Int) * 1099511627776 ≤ (-1416118500300 : Int) * 94333528312758560874779862994808568044778985327034162989972786306296324623811894123723278160281241651777461216489348814405186133952011763712000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogUp - q11EdgeEndpointPi082P01LogDown) / q11EdgeEndpointPi082P01LogDown)) + ((q11EdgeEndpointPi082P01LogK : Rat) * L2.lo))) = N3.frac (-1416118500300) 1099511627776 := root129_rup_cert (-1416118500300 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082P01LogPositive.lo = N3.frac (-708059250151) (549755813888) := by simp only [q11EdgeEndpointPi082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082P01LogPositive.hi = N3.frac (-354029625075) (274877906944) := by simp only [q11EdgeEndpointPi082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1416118500302 : Int) * 549755813888 = (-708059250151 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1416118500300 : Int) * 274877906944 = (-354029625075 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P01LogY * q11EdgeEndpointPi082P01LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P01LogY ^ 2))))) + ((q11EdgeEndpointPi082P01LogUp - q11EdgeEndpointPi082P01LogDown) / q11EdgeEndpointPi082P01LogDown)) + ((q11EdgeEndpointPi082P01LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082P01LogValue : QI := ⟨((-708059250151 : Rat) / 549755813888), ((-354029625075 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082P01LogValue_exact : logI q11EdgeEndpointPi082P01LogArgument = q11EdgeEndpointPi082P01LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P01LogArgument q11EdgeEndpointPi082P01LogK q11EdgeEndpointPi082P01LogPositive q11EdgeEndpointPi082P01LogValue q11EdgeEndpointPi082P01LogK_exact q11EdgeEndpointPi082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01LogArgument = N3.frac (1723969) (6250000) := by simp only [q11EdgeEndpointPi082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6250000 < (1723969 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P01LogPositive.lo = N3.frac (-708059250151) (549755813888) := by simp only [q11EdgeEndpointPi082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P01LogPositive.hi = N3.frac (-354029625075) (274877906944) := by simp only [q11EdgeEndpointPi082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P01LogValue.lo = N3.frac (-708059250151) (549755813888) := by simp only [q11EdgeEndpointPi082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P01LogValue.hi = N3.frac (-354029625075) (274877906944) := by simp only [q11EdgeEndpointPi082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-708059250151 : Int) * 549755813888 = (-708059250151 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P01LogPositive.lo = q11EdgeEndpointPi082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-354029625075 : Int) * 274877906944 = (-354029625075 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P01LogPositive.hi = q11EdgeEndpointPi082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P01AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P01AtanArgument = q11EdgeEndpointPi082P01AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P01AtanArgument = q11EdgeEndpointPi082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P01AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P01AtanMagnitude = q11EdgeEndpointPi082P01AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P01AtanMagnitude = q11EdgeEndpointPi082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P01AtanIndex_exact : atIdx q11EdgeEndpointPi082P01AtanReduced = q11EdgeEndpointPi082P01AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P01AtanIndex]
theorem q11EdgeEndpointPi082P01AtanRatio_exact : (q11EdgeEndpointPi082P01AtanReduced - (q11EdgeEndpointPi082P01AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P01AtanReduced * ((q11EdgeEndpointPi082P01AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P01AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P01AtanReduced - ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P01AtanReduced * ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P01AtanReduced * ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P01AtanReduced - ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P01AtanReduced * ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P01AtanReduced - ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P01AtanReduced * ((q11EdgeEndpointPi082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P01AtanDown_exact : rdn q11EdgeEndpointPi082P01AtanRatio = q11EdgeEndpointPi082P01AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P01AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P01AtanRatio) = q11EdgeEndpointPi082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P01AtanUp_exact : rup q11EdgeEndpointPi082P01AtanRatio = q11EdgeEndpointPi082P01AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P01AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P01AtanRatio) = q11EdgeEndpointPi082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P01AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P01AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P01AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P01AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P01AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P01AtanH6_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P01AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P01AtanH5_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P01AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH6)) = q11EdgeEndpointPi082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P01AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P01AtanH6 q11EdgeEndpointPi082P01AtanH5 q11EdgeEndpointPi082P01AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P01AtanH4_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P01AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH5)) = q11EdgeEndpointPi082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P01AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P01AtanH5 q11EdgeEndpointPi082P01AtanH4 q11EdgeEndpointPi082P01AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P01AtanH3_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P01AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH4)) = q11EdgeEndpointPi082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P01AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P01AtanH4 q11EdgeEndpointPi082P01AtanH3 q11EdgeEndpointPi082P01AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P01AtanH2_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P01AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH3)) = q11EdgeEndpointPi082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P01AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P01AtanH3 q11EdgeEndpointPi082P01AtanH2 q11EdgeEndpointPi082P01AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P01AtanH1_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P01AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH2)) = q11EdgeEndpointPi082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P01AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P01AtanH2 q11EdgeEndpointPi082P01AtanH1 q11EdgeEndpointPi082P01AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P01AtanH0_exact : hsum (-q11EdgeEndpointPi082P01AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P01AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P01AtanDown ^ 2)) * q11EdgeEndpointPi082P01AtanH1)) = q11EdgeEndpointPi082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P01AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P01AtanH1 q11EdgeEndpointPi082P01AtanH0 q11EdgeEndpointPi082P01AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P01AtanP0_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P01AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P01AtanP1_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P01AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01AtanP0 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01AtanP0 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = q11EdgeEndpointPi082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01AtanDown ^ 2) 0 q11EdgeEndpointPi082P01AtanP0 q11EdgeEndpointPi082P01AtanP1 q11EdgeEndpointPi082P01AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P01AtanP2_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P01AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01AtanP1 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01AtanP1 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = q11EdgeEndpointPi082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01AtanDown ^ 2) 1 q11EdgeEndpointPi082P01AtanP1 q11EdgeEndpointPi082P01AtanP2 q11EdgeEndpointPi082P01AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P01AtanP3_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P01AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01AtanP2 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01AtanP2 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = q11EdgeEndpointPi082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01AtanDown ^ 2) 2 q11EdgeEndpointPi082P01AtanP2 q11EdgeEndpointPi082P01AtanP3 q11EdgeEndpointPi082P01AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P01AtanP4_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P01AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01AtanP3 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01AtanP3 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = q11EdgeEndpointPi082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01AtanDown ^ 2) 3 q11EdgeEndpointPi082P01AtanP3 q11EdgeEndpointPi082P01AtanP4 q11EdgeEndpointPi082P01AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P01AtanP5_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P01AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01AtanP4 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01AtanP4 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = q11EdgeEndpointPi082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01AtanDown ^ 2) 4 q11EdgeEndpointPi082P01AtanP4 q11EdgeEndpointPi082P01AtanP5 q11EdgeEndpointPi082P01AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P01AtanP6_exact : (q11EdgeEndpointPi082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P01AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanDown) := pow_two q11EdgeEndpointPi082P01AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P01AtanP5 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P01AtanP5 * (q11EdgeEndpointPi082P01AtanDown ^ 2)) = q11EdgeEndpointPi082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P01AtanDown ^ 2) 5 q11EdgeEndpointPi082P01AtanP5 q11EdgeEndpointPi082P01AtanP6 q11EdgeEndpointPi082P01AtanP5_exact hBridge19
def q11EdgeEndpointPi082P01AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P01AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P01AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P01AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P01AtanSeries_exact : atser q11EdgeEndpointPi082P01AtanRatio = q11EdgeEndpointPi082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P01AtanRatio q11EdgeEndpointPi082P01AtanDown q11EdgeEndpointPi082P01AtanUp q11EdgeEndpointPi082P01AtanH0 q11EdgeEndpointPi082P01AtanP6 q11EdgeEndpointPi082P01AtanSeries
    q11EdgeEndpointPi082P01AtanDown_exact q11EdgeEndpointPi082P01AtanUp_exact q11EdgeEndpointPi082P01AtanH0_exact q11EdgeEndpointPi082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanH0) - ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanH0) + ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P01AtanUp - q11EdgeEndpointPi082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanH0) + ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P01AtanUp - q11EdgeEndpointPi082P01AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanH0) - ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanH0) + ((q11EdgeEndpointPi082P01AtanDown * q11EdgeEndpointPi082P01AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P01AtanUp - q11EdgeEndpointPi082P01AtanDown)) = q11EdgeEndpointPi082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P01AtanShifted_exact : atanS q11EdgeEndpointPi082P01AtanReduced = q11EdgeEndpointPi082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P01AtanReduced q11EdgeEndpointPi082P01AtanRatio q11EdgeEndpointPi082P01AtanIndex q11EdgeEndpointPi082P01AtanSeries q11EdgeEndpointPi082P01AtanShifted
    q11EdgeEndpointPi082P01AtanIndex_exact q11EdgeEndpointPi082P01AtanRatio_exact q11EdgeEndpointPi082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P01AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P01AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P01AtanSeries.lo) = q11EdgeEndpointPi082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P01AtanSeries.hi) = q11EdgeEndpointPi082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P01AtanPositive_exact : atanP q11EdgeEndpointPi082P01AtanMagnitude = q11EdgeEndpointPi082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P01AtanMagnitude q11EdgeEndpointPi082P01AtanReduced q11EdgeEndpointPi082P01AtanShifted q11EdgeEndpointPi082P01AtanPositive
    q11EdgeEndpointPi082P01AtanReduced_exact q11EdgeEndpointPi082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P01AtanShifted.lo = q11EdgeEndpointPi082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P01AtanShifted.hi = q11EdgeEndpointPi082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P01AtanValue_exact : atanI q11EdgeEndpointPi082P01AtanArgument = q11EdgeEndpointPi082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P01AtanArgument q11EdgeEndpointPi082P01AtanMagnitude q11EdgeEndpointPi082P01AtanPositive q11EdgeEndpointPi082P01AtanValue
    q11EdgeEndpointPi082P01AtanMagnitude_exact q11EdgeEndpointPi082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P01AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P01AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P01AtanPositive.lo) = q11EdgeEndpointPi082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P01AtanPositive.hi) = q11EdgeEndpointPi082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P01 : EV := ⟨⟨((474668112543 : Rat) / 549755813888), ((14833378517 : Rat) / 17179869184)⟩, ⟨((-708059250151 : Rat) / 1099511627776), ((-354029625075 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P01AtU_exact : edge q11EdgeEndpointPi082P01U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P01 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P01U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P01LogArgument q11EdgeEndpointPi082P01AtanArgument q11EdgeEndpointPi082P01LogValue q11EdgeEndpointPi082P01AtanValue q11EdgeEndpointPi082P01
    q11EdgeEndpointPi082P01LogArgument_exact q11EdgeEndpointPi082P01AtanArgument_exact q11EdgeEndpointPi082P01LogValue_exact q11EdgeEndpointPi082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P01U = N3.frac (-1313) (2500) := by simp only [q11EdgeEndpointPi082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1313 : Int) * 1 < (0 : Int) * 2500 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P01LogValue.lo = N3.frac (-708059250151) (549755813888) := by simp only [q11EdgeEndpointPi082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P01LogValue.hi = N3.frac (-354029625075) (274877906944) := by simp only [q11EdgeEndpointPi082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-708059250151 : Int) * (1099511627776 : Int) = (-708059250151 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) = N3.frac (-708059250151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-354029625075 : Int) * (549755813888 : Int) = (-354029625075 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) = N3.frac (-354029625075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-354029625075 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-903785438963 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) - (1 : Rat)) = N3.frac (-903785438963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1313 : Int) * (-903785438963 : Int) * (1374389534720000 : Int) = (1186670281358419 : Int) * 2500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) - (1 : Rat))) = N3.frac (1186670281358419) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1186670281358419 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (1186670281358419 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.lo)) = N3.frac (1186670281358419) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-708059250151 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1807570877927 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1807570877927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1313 : Int) * (-1807570877927 : Int) * (2748779069440000 : Int) = (2373340562718151 : Int) * 2500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) - (1 : Rat))) = N3.frac (2373340562718151) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2373340562718151 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (2373340562718151 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.hi)) = N3.frac (2373340562718151) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (949336225086 : Int) * 1374389534720000 ≤ (1186670281358419 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1186670281358419 : Int) * 1099511627776 < ((949336225086 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.lo))) = N3.frac (949336225086) 1099511627776 := root129_rdn_cert (949336225086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((949336225088 : Int)-1) * 2748779069440000 < (2373340562718151 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2373340562718151 : Int) * 1099511627776 ≤ (949336225088 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.hi))) = N3.frac (949336225088) 1099511627776 := root129_rup_cert (949336225088 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P01.g.lo = N3.frac (474668112543) (549755813888) := by simp only [q11EdgeEndpointPi082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (949336225086 : Int) * 549755813888 = (474668112543 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.lo))) = q11EdgeEndpointPi082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P01.g.hi = N3.frac (14833378517) (17179869184) := by simp only [q11EdgeEndpointPi082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (949336225088 : Int) * 17179869184 = (14833378517 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P01AtanValue.hi))) = q11EdgeEndpointPi082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P01.l.lo = N3.frac (-708059250151) (1099511627776) := by simp only [q11EdgeEndpointPi082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-708059250151 : Int) * 1099511627776 = (-708059250151 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.lo) = q11EdgeEndpointPi082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P01.l.hi = N3.frac (-354029625075) (549755813888) := by simp only [q11EdgeEndpointPi082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-354029625075 : Int) * 549755813888 = (-354029625075 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P01LogValue.hi) = q11EdgeEndpointPi082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P01.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P01AtanValue.lo = q11EdgeEndpointPi082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P01.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P01AtanValue.hi = q11EdgeEndpointPi082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P01_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 1) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P01 := by
  rw [q11EdgeEndpointPi082P01U_exact]
  exact q11EdgeEndpointPi082P01AtU_exact

end Li2Lean.P0.Q11Data
end
