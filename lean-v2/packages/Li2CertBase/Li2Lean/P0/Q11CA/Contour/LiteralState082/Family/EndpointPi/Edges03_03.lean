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

def q11EdgeEndpointPi082P03U : Rat := ((-969 : Rat) / 1250)
def q11EdgeEndpointPi082P03LogArgument : Rat := ((938961 : Rat) / 1562500)
def q11EdgeEndpointPi082P03AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P03U_exact : q11EdgeEndpointPi082X - pinnedEdge 3 = q11EdgeEndpointPi082P03U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (20 : Int) * 5000) * (1250 : Int) = (-969 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 3) = N3.frac (-969) (1250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P03U = N3.frac (-969) (1250) := by simp only [q11EdgeEndpointPi082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-969 : Int) * 1250 = (-969 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 3) = q11EdgeEndpointPi082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P03LogArgument_exact : q11EdgeEndpointPi082P03U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P03LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P03U = N3.frac (-969) (1250) := by simp only [q11EdgeEndpointPi082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-969 : Int) * (-969 : Int) * (1562500 : Int) = (938961 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03U * q11EdgeEndpointPi082P03U) = N3.frac (938961) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03U ^ 2) = (q11EdgeEndpointPi082P03U * q11EdgeEndpointPi082P03U) := pow_two q11EdgeEndpointPi082P03U
  have hBridge8 : (q11EdgeEndpointPi082P03U ^ 2) = N3.frac (938961) (1562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpointPi082Y ^ 2) = (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082Y) := pow_two q11EdgeEndpointPi082Y
  have hBridge16 : (q11EdgeEndpointPi082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((938961 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (938961 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P03U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (938961) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P03LogArgument = N3.frac (938961) (1562500) := by simp only [q11EdgeEndpointPi082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (938961 : Int) * 1562500 = (938961 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P03U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P03AtanArgument_exact : q11EdgeEndpointPi082P03U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P03AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P03U = N3.frac (-969) (1250) := by simp only [q11EdgeEndpointPi082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P03U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P03U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P03U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P03AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P03LogK : Int := -1
def q11EdgeEndpointPi082P03LogDown : Rat := ((330367532009 : Rat) / 274877906944)
def q11EdgeEndpointPi082P03LogUp : Rat := ((1321470128037 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P03LogY : Rat := ((55489625065 : Rat) / 605245438953)
theorem q11EdgeEndpointPi082P03LogK_exact : logRed q11EdgeEndpointPi082P03LogArgument = q11EdgeEndpointPi082P03LogK := by
  have hBridge1 : q11EdgeEndpointPi082P03LogArgument = N3.frac (938961) (1562500) := by simp only [q11EdgeEndpointPi082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (704141 : Int) * 938961 + (-423143 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P03LogArgument.num = (938961 : Int) ∧ q11EdgeEndpointPi082P03LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (704141) (-423143) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 19 ≤ 938961 := by decide +kernel
  have hInt6 : (938961 : Nat) < 2 ^ (19 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 938961 = 19 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 20 ≤ 1562500 := by decide +kernel
  have hInt9 : (1562500 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1562500 = 20 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (938961 : Int) * 2 * (781250 : Int) = (938961 : Int) * 1562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P03LogArgument / pow2z (-1 : Int)) = N3.frac (938961) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (781250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (938961 : Int) * 3 ≤ (4 : Int) * 781250 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P03LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (781250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 781250 ≤ (938961 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (19 : Int) - 20 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 938961 : Int) - (Nat.log2 1562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeEndpointPi082P03LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeEndpointPi082P03LogDown_exact : rdn (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK) = q11EdgeEndpointPi082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeEndpointPi082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeEndpointPi082P03LogK]
  have hBridge9 : pow2z q11EdgeEndpointPi082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeEndpointPi082P03LogArgument = N3.frac (938961) (1562500) := by simp only [q11EdgeEndpointPi082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (938961 : Int) * 2 * (781250 : Int) = (938961 : Int) * 1562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK) = N3.frac (938961) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (781250 : Nat) := by decide +kernel
  have hInt18 : (1321470128036 : Int) * 781250 ≤ (938961 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (938961 : Int) * 1099511627776 < ((1321470128036 : Int)+1) * 781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK)) = N3.frac (1321470128036) 1099511627776 := root129_rdn_cert (1321470128036 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeEndpointPi082P03LogDown = N3.frac (330367532009) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1321470128036 : Int) * 274877906944 = (330367532009 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK)) = q11EdgeEndpointPi082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeEndpointPi082P03LogUp_exact : rup (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK) = q11EdgeEndpointPi082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeEndpointPi082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeEndpointPi082P03LogK]
  have hBridge16 : pow2z q11EdgeEndpointPi082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeEndpointPi082P03LogArgument = N3.frac (938961) (1562500) := by simp only [q11EdgeEndpointPi082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (938961 : Int) * 2 * (781250 : Int) = (938961 : Int) * 1562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK) = N3.frac (938961) (781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (781250 : Nat) := by decide +kernel
  have hInt25 : ((1321470128037 : Int)-1) * 781250 < (938961 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (938961 : Int) * 1099511627776 ≤ (1321470128037 : Int) * 781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK)) = N3.frac (1321470128037) 1099511627776 := root129_rup_cert (1321470128037 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeEndpointPi082P03LogUp = N3.frac (1321470128037) (1099511627776) := by simp only [q11EdgeEndpointPi082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1321470128037 : Int) * 1099511627776 = (1321470128037 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeEndpointPi082P03LogArgument / pow2z q11EdgeEndpointPi082P03LogK)) = q11EdgeEndpointPi082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeEndpointPi082P03LogY_exact : logCoordinate q11EdgeEndpointPi082P03LogDown = q11EdgeEndpointPi082P03LogY := by
  have hBridge1 : q11EdgeEndpointPi082P03LogDown = N3.frac (330367532009) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((330367532009 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (55489625065 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P03LogDown - (1 : Rat)) = N3.frac (55489625065) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((330367532009 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (605245438953 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P03LogDown + (1 : Rat)) = N3.frac (605245438953) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55489625065 : Int) * 274877906944 * (605245438953 : Int) = (55489625065 : Int) * 274877906944 * (605245438953 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P03LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P03LogDown + (1 : Rat))) = N3.frac (55489625065) (605245438953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P03LogDown = ((q11EdgeEndpointPi082P03LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P03LogDown = N3.frac (55489625065) (605245438953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55489625065 : Int) * 605245438953 = (55489625065 : Int) * 605245438953 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P03LogDown = q11EdgeEndpointPi082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P03LogH0 : Rat := ((72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364 : Rat) / 72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539)
def q11EdgeEndpointPi082P03LogH1 : Rat := ((66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137 : Rat) / 198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371)
def q11EdgeEndpointPi082P03LogH2 : Rat := ((543999570409492078461922474084345588506766134539464217467890905014787744 : Rat) / 2703658541668591210621176387065664134100987784603021528343585716567753095)
def q11EdgeEndpointPi082P03LogH3 : Rat := ((1485826751290404845910860242947346776020413223191 : Rat) / 10332771525690617940887808664056734337952998259437)
def q11EdgeEndpointPi082P03LogH4 : Rat := ((450806037946243848154036 : Rat) / 4029542455107506147098299)
def q11EdgeEndpointPi082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P03LogP1 : Rat := ((3079098489854276254225 : Rat) / 366322041373409649736209)
def q11EdgeEndpointPi082P03LogP2 : Rat := ((9480847510222884568875342650582696830350625 : Rat) / 134191837995982051180361151481256290103285691681)
def q11EdgeEndpointPi082P03LogP3 : Rat := ((29192463251265958827157107209139818520380868039536337218387640625 : Rat) / 49157428030338022011294116128466620620017959720054936878974285755777329)
def q11EdgeEndpointPi082P03LogP4 : Rat := ((89886469512099469319728109269390269948049654334931977958900968629413165052160437890625 : Rat) / 18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761)
def q11EdgeEndpointPi082P03LogP5 : Rat := ((276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625 : Rat) / 6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049)
def q11EdgeEndpointPi082P03LogP6 : Rat := ((852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625 : Rat) / 2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241)
theorem q11EdgeEndpointPi082P03LogH6_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 6 0 = q11EdgeEndpointPi082P03LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P03LogH5_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 5 1 = q11EdgeEndpointPi082P03LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3079098489854276254225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 366322041373409649736209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH6)) = q11EdgeEndpointPi082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 5 0 q11EdgeEndpointPi082P03LogH6 q11EdgeEndpointPi082P03LogH5 q11EdgeEndpointPi082P03LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P03LogH4_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 4 2 = q11EdgeEndpointPi082P03LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH4 = N3.frac (450806037946243848154036) (4029542455107506147098299) := by simp only [q11EdgeEndpointPi082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4029542455107506147098299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3079098489854276254225 : Int) * (1 : Int) * (4029542455107506147098299 : Int) = (3079098489854276254225 : Int) * 366322041373409649736209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH5) = N3.frac (3079098489854276254225) (4029542455107506147098299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4029542455107506147098299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4029542455107506147098299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4029542455107506147098299 + (3079098489854276254225 : Int) * 9) * (4029542455107506147098299 : Int) = (450806037946243848154036 : Int) * 9 * 4029542455107506147098299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH5)) = N3.frac (450806037946243848154036) (4029542455107506147098299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4029542455107506147098299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4029542455107506147098299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (450806037946243848154036 : Int) * 4029542455107506147098299 = (450806037946243848154036 : Int) * 4029542455107506147098299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH5)) = q11EdgeEndpointPi082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 4 1 q11EdgeEndpointPi082P03LogH5 q11EdgeEndpointPi082P03LogH4 q11EdgeEndpointPi082P03LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P03LogH3_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 3 3 = q11EdgeEndpointPi082P03LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH3 = N3.frac (1485826751290404845910860242947346776020413223191) (10332771525690617940887808664056734337952998259437) := by simp only [q11EdgeEndpointPi082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P03LogH4 = N3.frac (450806037946243848154036) (4029542455107506147098299) := by simp only [q11EdgeEndpointPi082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4029542455107506147098299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1476110217955802562983972666293819191136142608491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3079098489854276254225 : Int) * (450806037946243848154036 : Int) * (1476110217955802562983972666293819191136142608491 : Int) = (1388076190657468989555368093361083554895802100 : Int) * 366322041373409649736209 * 4029542455107506147098299 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH4) = N3.frac (1388076190657468989555368093361083554895802100) (1476110217955802562983972666293819191136142608491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1476110217955802562983972666293819191136142608491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10332771525690617940887808664056734337952998259437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1476110217955802562983972666293819191136142608491 + (1388076190657468989555368093361083554895802100 : Int) * 7) * (10332771525690617940887808664056734337952998259437 : Int) = (1485826751290404845910860242947346776020413223191 : Int) * 7 * 1476110217955802562983972666293819191136142608491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH4)) = N3.frac (1485826751290404845910860242947346776020413223191) (10332771525690617940887808664056734337952998259437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10332771525690617940887808664056734337952998259437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10332771525690617940887808664056734337952998259437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1485826751290404845910860242947346776020413223191 : Int) * 10332771525690617940887808664056734337952998259437 = (1485826751290404845910860242947346776020413223191 : Int) * 10332771525690617940887808664056734337952998259437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH4)) = q11EdgeEndpointPi082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 3 2 q11EdgeEndpointPi082P03LogH4 q11EdgeEndpointPi082P03LogH3 q11EdgeEndpointPi082P03LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P03LogH2_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 2 4 = q11EdgeEndpointPi082P03LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH2 = N3.frac (543999570409492078461922474084345588506766134539464217467890905014787744) (2703658541668591210621176387065664134100987784603021528343585716567753095) := by simp only [q11EdgeEndpointPi082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P03LogH3 = N3.frac (1485826751290404845910860242947346776020413223191) (10332771525690617940887808664056734337952998259437) := by simp only [q11EdgeEndpointPi082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10332771525690617940887808664056734337952998259437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (540731708333718242124235277413132826820197556920604305668717143313550619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3079098489854276254225 : Int) * (1485826751290404845910860242947346776020413223191 : Int) * (540731708333718242124235277413132826820197556920604305668717143313550619 : Int) = (653572415154767267537439334242552337313715523771982359834752340247425 : Int) * 366322041373409649736209 * 10332771525690617940887808664056734337952998259437 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH3) = N3.frac (653572415154767267537439334242552337313715523771982359834752340247425) (540731708333718242124235277413132826820197556920604305668717143313550619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (540731708333718242124235277413132826820197556920604305668717143313550619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2703658541668591210621176387065664134100987784603021528343585716567753095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 540731708333718242124235277413132826820197556920604305668717143313550619 + (653572415154767267537439334242552337313715523771982359834752340247425 : Int) * 5) * (2703658541668591210621176387065664134100987784603021528343585716567753095 : Int) = (543999570409492078461922474084345588506766134539464217467890905014787744 : Int) * 5 * 540731708333718242124235277413132826820197556920604305668717143313550619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH3)) = N3.frac (543999570409492078461922474084345588506766134539464217467890905014787744) (2703658541668591210621176387065664134100987784603021528343585716567753095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2703658541668591210621176387065664134100987784603021528343585716567753095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2703658541668591210621176387065664134100987784603021528343585716567753095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (543999570409492078461922474084345588506766134539464217467890905014787744 : Int) * 2703658541668591210621176387065664134100987784603021528343585716567753095 = (543999570409492078461922474084345588506766134539464217467890905014787744 : Int) * 2703658541668591210621176387065664134100987784603021528343585716567753095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH3)) = q11EdgeEndpointPi082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 2 3 q11EdgeEndpointPi082P03LogH3 q11EdgeEndpointPi082P03LogH2 q11EdgeEndpointPi082P03LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P03LogH1_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 1 5 = q11EdgeEndpointPi082P03LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH1 = N3.frac (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137) (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371) := by simp only [q11EdgeEndpointPi082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P03LogH2 = N3.frac (543999570409492078461922474084345588506766134539464217467890905014787744) (2703658541668591210621176387065664134100987784603021528343585716567753095) := by simp only [q11EdgeEndpointPi082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2703658541668591210621176387065664134100987784603021528343585716567753095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3079098489854276254225 : Int) * (543999570409492078461922474084345588506766134539464217467890905014787744 : Int) * (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) = (335005651145848417071800995232302218115623751439359673471481235756953224350619391635551643680 : Int) * 366322041373409649736209 * 2703658541668591210621176387065664134100987784603021528343585716567753095 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH2) = N3.frac (335005651145848417071800995232302218115623751439359673471481235756953224350619391635551643680) (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 + (335005651145848417071800995232302218115623751439359673471481235756953224350619391635551643680 : Int) * 3) * (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) = (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137 : Int) * 3 * 198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH2)) = N3.frac (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137) (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137 : Int) * 198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 = (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137 : Int) * 198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH2)) = q11EdgeEndpointPi082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 1 4 q11EdgeEndpointPi082P03LogH2 q11EdgeEndpointPi082P03LogH1 q11EdgeEndpointPi082P03LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P03LogH0_exact : hsum (q11EdgeEndpointPi082P03LogY ^ 2) 0 6 = q11EdgeEndpointPi082P03LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge8 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P03LogH0 = N3.frac (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364) (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539) := by simp only [q11EdgeEndpointPi082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P03LogH1 = N3.frac (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137) (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371) := by simp only [q11EdgeEndpointPi082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3079098489854276254225 : Int) * (66362320061858786211751033096347668875839288843680128122405991776061926473000483373718391198137 : Int) * (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) = (204336119485695529360101934227032848886090972980972643977493587738695777122595225221278139182809074357730686158378825 : Int) * 366322041373409649736209 * 198081943232138813384037696303346099973170995276722305346803531620914919745949591946248518663371 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH1) = N3.frac (204336119485695529360101934227032848886090972980972643977493587738695777122595225221278139182809074357730686158378825) (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 + (204336119485695529360101934227032848886090972980972643977493587738695777122595225221278139182809074357730686158378825 : Int) * 1) * (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) = (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364 : Int) * 1 * 72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH1)) = N3.frac (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364) (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364 : Int) * 72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 = (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364 : Int) * 72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P03LogY ^ 2) * q11EdgeEndpointPi082P03LogH1)) = q11EdgeEndpointPi082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 0 5 q11EdgeEndpointPi082P03LogH1 q11EdgeEndpointPi082P03LogH0 q11EdgeEndpointPi082P03LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P03LogP0_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P03LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P03LogP1_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P03LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP1 = N3.frac (3079098489854276254225) (366322041373409649736209) := by simp only [q11EdgeEndpointPi082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge10 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3079098489854276254225 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 1 * 366322041373409649736209 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03LogP0 * (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3079098489854276254225 : Int) * 366322041373409649736209 = (3079098489854276254225 : Int) * 366322041373409649736209 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03LogP0 * (q11EdgeEndpointPi082P03LogY ^ 2)) = q11EdgeEndpointPi082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 0 q11EdgeEndpointPi082P03LogP0 q11EdgeEndpointPi082P03LogP1 q11EdgeEndpointPi082P03LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P03LogP2_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P03LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP2 = N3.frac (9480847510222884568875342650582696830350625) (134191837995982051180361151481256290103285691681) := by simp only [q11EdgeEndpointPi082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03LogP1 = N3.frac (3079098489854276254225) (366322041373409649736209) := by simp only [q11EdgeEndpointPi082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge10 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge9.trans hBridge8
  have hInt11 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (134191837995982051180361151481256290103285691681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3079098489854276254225 : Int) * (3079098489854276254225 : Int) * (134191837995982051180361151481256290103285691681 : Int) = (9480847510222884568875342650582696830350625 : Int) * 366322041373409649736209 * 366322041373409649736209 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03LogP1 * (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (9480847510222884568875342650582696830350625) (134191837995982051180361151481256290103285691681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134191837995982051180361151481256290103285691681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (134191837995982051180361151481256290103285691681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9480847510222884568875342650582696830350625 : Int) * 134191837995982051180361151481256290103285691681 = (9480847510222884568875342650582696830350625 : Int) * 134191837995982051180361151481256290103285691681 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03LogP1 * (q11EdgeEndpointPi082P03LogY ^ 2)) = q11EdgeEndpointPi082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 1 q11EdgeEndpointPi082P03LogP1 q11EdgeEndpointPi082P03LogP2 q11EdgeEndpointPi082P03LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P03LogP3_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P03LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP3 = N3.frac (29192463251265958827157107209139818520380868039536337218387640625) (49157428030338022011294116128466620620017959720054936878974285755777329) := by simp only [q11EdgeEndpointPi082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03LogP2 = N3.frac (9480847510222884568875342650582696830350625) (134191837995982051180361151481256290103285691681) := by simp only [q11EdgeEndpointPi082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge10 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge9.trans hBridge8
  have hInt11 : (134191837995982051180361151481256290103285691681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49157428030338022011294116128466620620017959720054936878974285755777329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9480847510222884568875342650582696830350625 : Int) * (3079098489854276254225 : Int) * (49157428030338022011294116128466620620017959720054936878974285755777329 : Int) = (29192463251265958827157107209139818520380868039536337218387640625 : Int) * 134191837995982051180361151481256290103285691681 * 366322041373409649736209 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03LogP2 * (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (29192463251265958827157107209139818520380868039536337218387640625) (49157428030338022011294116128466620620017959720054936878974285755777329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49157428030338022011294116128466620620017959720054936878974285755777329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49157428030338022011294116128466620620017959720054936878974285755777329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29192463251265958827157107209139818520380868039536337218387640625 : Int) * 49157428030338022011294116128466620620017959720054936878974285755777329 = (29192463251265958827157107209139818520380868039536337218387640625 : Int) * 49157428030338022011294116128466620620017959720054936878974285755777329 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03LogP2 * (q11EdgeEndpointPi082P03LogY ^ 2)) = q11EdgeEndpointPi082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 2 q11EdgeEndpointPi082P03LogP2 q11EdgeEndpointPi082P03LogP3 q11EdgeEndpointPi082P03LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P03LogP4_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P03LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP4 = N3.frac (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625) (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761) := by simp only [q11EdgeEndpointPi082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03LogP3 = N3.frac (29192463251265958827157107209139818520380868039536337218387640625) (49157428030338022011294116128466620620017959720054936878974285755777329) := by simp only [q11EdgeEndpointPi082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge10 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge9.trans hBridge8
  have hInt11 : (49157428030338022011294116128466620620017959720054936878974285755777329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29192463251265958827157107209139818520380868039536337218387640625 : Int) * (3079098489854276254225 : Int) * (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 : Int) = (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625 : Int) * 49157428030338022011294116128466620620017959720054936878974285755777329 * 366322041373409649736209 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03LogP3 * (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625) (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625 : Int) * 18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 = (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625 : Int) * 18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03LogP3 * (q11EdgeEndpointPi082P03LogY ^ 2)) = q11EdgeEndpointPi082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 3 q11EdgeEndpointPi082P03LogP3 q11EdgeEndpointPi082P03LogP4 q11EdgeEndpointPi082P03LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P03LogP5_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P03LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP5 = N3.frac (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625) (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049) := by simp only [q11EdgeEndpointPi082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03LogP4 = N3.frac (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625) (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761) := by simp only [q11EdgeEndpointPi082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge10 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge9.trans hBridge8
  have hInt11 : (18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89886469512099469319728109269390269948049654334931977958900968629413165052160437890625 : Int) * (3079098489854276254225 : Int) * (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 : Int) = (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625 : Int) * 18007449384739892125821608754849645452106454116065664122436684692810447249631781086022592605761 * 366322041373409649736209 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03LogP4 * (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625) (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625 : Int) * 6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 = (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625 : Int) * 6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03LogP4 * (q11EdgeEndpointPi082P03LogY ^ 2)) = q11EdgeEndpointPi082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 4 q11EdgeEndpointPi082P03LogP4 q11EdgeEndpointPi082P03LogP5 q11EdgeEndpointPi082P03LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P03LogP6_exact : (q11EdgeEndpointPi082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P03LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P03LogP6 = N3.frac (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625) (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241) := by simp only [q11EdgeEndpointPi082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03LogP5 = N3.frac (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625) (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049) := by simp only [q11EdgeEndpointPi082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge10 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge9.trans hBridge8
  have hInt11 : (6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (276769292533037919680382677108274112230438020420542797300585000308362657947274121295263080390563885244140625 : Int) * (3079098489854276254225 : Int) * (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 : Int) = (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625 : Int) * 6596525618546266905049035900070872773964737936914644942116005609189343036388961677924298009234576910747817267583700049 * 366322041373409649736209 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03LogP5 * (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625) (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625 : Int) * 2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 = (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625 : Int) * 2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03LogP5 * (q11EdgeEndpointPi082P03LogY ^ 2)) = q11EdgeEndpointPi082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03LogY ^ 2) 5 q11EdgeEndpointPi082P03LogP5 q11EdgeEndpointPi082P03LogP6 q11EdgeEndpointPi082P03LogP5_exact hBridge19
def q11EdgeEndpointPi082P03LogPositive : QI := ⟨((-279973283967 : Rat) / 549755813888), ((-139986641983 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082P03LogPositive_exact : logPos q11EdgeEndpointPi082P03LogArgument q11EdgeEndpointPi082P03LogK = q11EdgeEndpointPi082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P03LogArgument q11EdgeEndpointPi082P03LogK q11EdgeEndpointPi082P03LogDown q11EdgeEndpointPi082P03LogUp q11EdgeEndpointPi082P03LogY q11EdgeEndpointPi082P03LogH0 q11EdgeEndpointPi082P03LogP6 q11EdgeEndpointPi082P03LogPositive
    q11EdgeEndpointPi082P03LogDown_exact q11EdgeEndpointPi082P03LogUp_exact q11EdgeEndpointPi082P03LogY_exact q11EdgeEndpointPi082P03LogH0_exact q11EdgeEndpointPi082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03LogDown = N3.frac (330367532009) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P03LogUp = N3.frac (1321470128037) (1099511627776) := by simp only [q11EdgeEndpointPi082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P03LogY = N3.frac (55489625065) (605245438953) := by simp only [q11EdgeEndpointPi082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P03LogH0 = N3.frac (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364) (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539) := by simp only [q11EdgeEndpointPi082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P03LogP6 = N3.frac (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625) (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241) := by simp only [q11EdgeEndpointPi082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (330367532009 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (605245438953 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 605245438953 ≤ (55489625065 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55489625065 : Int) * (72766117923494631484899496835006633362498208279042067007253555288821469177401173682388556240763155092583720629579079364 : Int) * (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) = (4037764601010293455637417288581672252072945809138323195595106418364951110376445098726686379446613345553916019858048862676238658660 : Int) * 605245438953 * 72561781804008935955539394900779600513612117306061094363276061701082773400278578457167278101580346018225989943420700539 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0) = N3.frac (4037764601010293455637417288581672252072945809138323195595106418364951110376445098726686379446613345553916019858048862676238658660) (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4037764601010293455637417288581672252072945809138323195595106418364951110376445098726686379446613345553916019858048862676238658660 : Int) * (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) = (8075529202020586911274834577163344504145891618276646391190212836729902220752890197453372758893226691107832039716097725352477317320 : Int) * 1 * 43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) = N3.frac (8075529202020586911274834577163344504145891618276646391190212836729902220752890197453372758893226691107832039716097725352477317320) (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1462546993615668783923347569703252744930798046736119785427826299136464897411608803896901300394285087546836239382099153466599435754099201993471479909209673 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55489625065 : Int) * (852199910676513475577196560110305430981192191835800323843949913384791189614124109923109537577466438465188760462942827754150390625 : Int) * (1462546993615668783923347569703252744930798046736119785427826299136464897411608803896901300394285087546836239382099153466599435754099201993471479909209673 : Int) = (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * 605245438953 * 2416452730557862266285606980375239594343203811685808283434349496118845306538847843022286945340091317859266893742729546570788325168901030374241 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) = N3.frac (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625) (1462546993615668783923347569703252744930798046736119785427826299136464897411608803896901300394285087546836239382099153466599435754099201993471479909209673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (605245438953 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (55489625065 : Int) * (55489625065 : Int) * (366322041373409649736209 : Int) = (3079098489854276254225 : Int) * 605245438953 * 605245438953 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) = N3.frac (3079098489854276254225) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082P03LogY ^ 2) = (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogY) := pow_two q11EdgeEndpointPi082P03LogY
  have hBridge38 : (q11EdgeEndpointPi082P03LogY ^ 2) = N3.frac (3079098489854276254225) (366322041373409649736209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 366322041373409649736209 - (3079098489854276254225 : Int) * 1) * (366322041373409649736209 : Int) = (363242942883555373481984 : Int) * 1 * 366322041373409649736209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2)) = N3.frac (363242942883555373481984) (366322041373409649736209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1462546993615668783923347569703252744930798046736119785427826299136464897411608803896901300394285087546836239382099153466599435754099201993471479909209673 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (366322041373409649736209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1450253640416120354746764137343861413699185085936163979999283438688238148204996296454505109761780342934413871447997180395513389476963731086317918091214848 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (363242942883555373481984 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * 366322041373409649736209 * (1450253640416120354746764137343861413699185085936163979999283438688238148204996296454505109761780342934413871447997180395513389476963731086317918091214848 : Int) = (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * 1462546993615668783923347569703252744930798046736119785427826299136464897411608803896901300394285087546836239382099153466599435754099201993471479909209673 * (363242942883555373481984 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))) = N3.frac (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625) (1450253640416120354746764137343861413699185085936163979999283438688238148204996296454505109761780342934413871447997180395513389476963731086317918091214848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1450253640416120354746764137343861413699185085936163979999283438688238148204996296454505109761780342934413871447997180395513389476963731086317918091214848 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * (725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 : Int) = (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * 1 * 1450253640416120354746764137343861413699185085936163979999283438688238148204996296454505109761780342934413871447997180395513389476963731086317918091214848 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2)))) = N3.frac (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625) (725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeEndpointPi082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeEndpointPi082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeEndpointPi082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeEndpointPi082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1321470128037 : Int) * 274877906944 - (330367532009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082P03LogUp - q11EdgeEndpointPi082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1321470128036 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (330367532009 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1321470128036 : Int) = (1 : Int) * 1099511627776 * (330367532009 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082P03LogUp - q11EdgeEndpointPi082P03LogDown) / q11EdgeEndpointPi082P03LogDown) = N3.frac (1) (1321470128036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2658798340762887317035734251797079258448505990882967296665352970928436605042493210166592701229930628713092097654661497391774547374433506991582849833893888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((8075529202020586911274834577163344504145891618276646391190212836729902220752890197453372758893226691107832039716097725352477317320 : Int) * 725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 - (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * 43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667) * (2658798340762887317035734251797079258448505990882967296665352970928436605042493210166592701229930628713092097654661497391774547374433506991582849833893888 : Int) = (488896498780501202132767785739572972275562607321433267790741384502040692205090290465854565408969258316570726717113047378661801322819710514864247961469855 : Int) * 43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 * 725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) = N3.frac (488896498780501202132767785739572972275562607321433267790741384502040692205090290465854565408969258316570726717113047378661801322819710514864247961469855) (2658798340762887317035734251797079258448505990882967296665352970928436605042493210166592701229930628713092097654661497391774547374433506991582849833893888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2658798340762887317035734251797079258448505990882967296665352970928436605042493210166592701229930628713092097654661497391774547374433506991582849833893888 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1267813845044559153097025991343059186195614810410960815746952519859522154351469616969391203513112367970033692195254086204421304404465440269271302144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((488896498780501202132767785739572972275562607321433267790741384502040692205090290465854565408969258316570726717113047378661801322819710514864247961469855 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2658798340762887317035734251797079258448505990882967296665352970928436605042493210166592701229930628713092097654661497391774547374433506991582849833893888) * (1267813845044559153097025991343059186195614810410960815746952519859522154351469616969391203513112367970033692195254086204421304404465440269271302144000000000000000000000 : Int) = (-645657575033547806704929976955234778470919973083887053303652401427690120361135793626681716567056914324049961523975283223054020716015662122505072456419890908364192495317 : Int) * 2658798340762887317035734251797079258448505990882967296665352970928436605042493210166592701229930628713092097654661497391774547374433506991582849833893888 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogK : Rat) * L2.hi)) = N3.frac (-645657575033547806704929976955234778470919973083887053303652401427690120361135793626681716567056914324049961523975283223054020716015662122505072456419890908364192495317) (1267813845044559153097025991343059186195614810410960815746952519859522154351469616969391203513112367970033692195254086204421304404465440269271302144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((8075529202020586911274834577163344504145891618276646391190212836729902220752890197453372758893226691107832039716097725352477317320 : Int) * 725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 + (47288253523866223261198671584328583407779589791674114014306360262361288185003068888010194219099141063054218372540793338608681173404541015625 : Int) * 43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667) * (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 : Int) = (1466689496342543947975828414130465287601543050799270954347640984014436816541042819737633763742443999222532361254726334940181301421908522530407643786753315 : Int) * 43917687479179196657544905558606359194769150190486674905336574007388955062038240590791058743539221048798815021658625532073818695667 * 725126820208060177373382068671930706849592542968081989999641719344119074102498148227252554880890171467206935723998590197756694738481865543158959045607424 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) = N3.frac (1466689496342543947975828414130465287601543050799270954347640984014436816541042819737633763742443999222532361254726334940181301421908522530407643786753315) (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1321470128036 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1466689496342543947975828414130465287601543050799270954347640984014436816541042819737633763742443999222532361254726334940181301421908522530407643786753315 : Int) * 1321470128036 + (1 : Int) * 7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664) * (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 : Int) = (1466689496348579948981877160708631939794362984369804150966452262063787359940544234916611936364486473336859267037059318319431775928678687341790784327759139 : Int) * 7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 * 1321470128036 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogUp - q11EdgeEndpointPi082P03LogDown) / q11EdgeEndpointPi082P03LogDown)) = N3.frac (1466689496348579948981877160708631939794362984369804150966452262063787359940544234916611936364486473336859267037059318319431775928678687341790784327759139) (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3803441535133677459291077974029177558586844431232882447240857559578566463054408850908173610539337103910101076585762258613263913213396320807813906432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1466689496348579948981877160708631939794362984369804150966452262063787359940544234916611936364486473336859267037059318319431775928678687341790784327759139 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664) * (3803441535133677459291077974029177558586844431232882447240857559578566463054408850908173610539337103910101076585762258613263913213396320807813906432000000000000000000000 : Int) = (-1936972725097269157022963397303901621580485308178693828325276420758407301269302622411496589581205104803029637212931380947016195633276697762124018216564553572558689360769 : Int) * 7976395022288661951107202755391237775345517972648901889996058912785309815127479630499778103689791886139276292963984492175323642123300520974748549501681664 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogUp - q11EdgeEndpointPi082P03LogDown) / q11EdgeEndpointPi082P03LogDown)) + ((q11EdgeEndpointPi082P03LogK : Rat) * L2.lo)) = N3.frac (-1936972725097269157022963397303901621580485308178693828325276420758407301269302622411496589581205104803029637212931380947016195633276697762124018216564553572558689360769) (3803441535133677459291077974029177558586844431232882447240857559578566463054408850908173610539337103910101076585762258613263913213396320807813906432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1267813845044559153097025991343059186195614810410960815746952519859522154351469616969391203513112367970033692195254086204421304404465440269271302144000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-559946567934 : Int) * 1267813845044559153097025991343059186195614810410960815746952519859522154351469616969391203513112367970033692195254086204421304404465440269271302144000000000000000000000 ≤ (-645657575033547806704929976955234778470919973083887053303652401427690120361135793626681716567056914324049961523975283223054020716015662122505072456419890908364192495317 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-645657575033547806704929976955234778470919973083887053303652401427690120361135793626681716567056914324049961523975283223054020716015662122505072456419890908364192495317 : Int) * 1099511627776 < ((-559946567934 : Int)+1) * 1267813845044559153097025991343059186195614810410960815746952519859522154351469616969391203513112367970033692195254086204421304404465440269271302144000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogK : Rat) * L2.hi))) = N3.frac (-559946567934) 1099511627776 := root129_rdn_cert (-559946567934 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3803441535133677459291077974029177558586844431232882447240857559578566463054408850908173610539337103910101076585762258613263913213396320807813906432000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-559946567932 : Int)-1) * 3803441535133677459291077974029177558586844431232882447240857559578566463054408850908173610539337103910101076585762258613263913213396320807813906432000000000000000000000 < (-1936972725097269157022963397303901621580485308178693828325276420758407301269302622411496589581205104803029637212931380947016195633276697762124018216564553572558689360769 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-1936972725097269157022963397303901621580485308178693828325276420758407301269302622411496589581205104803029637212931380947016195633276697762124018216564553572558689360769 : Int) * 1099511627776 ≤ (-559946567932 : Int) * 3803441535133677459291077974029177558586844431232882447240857559578566463054408850908173610539337103910101076585762258613263913213396320807813906432000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogUp - q11EdgeEndpointPi082P03LogDown) / q11EdgeEndpointPi082P03LogDown)) + ((q11EdgeEndpointPi082P03LogK : Rat) * L2.lo))) = N3.frac (-559946567932) 1099511627776 := root129_rup_cert (-559946567932 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082P03LogPositive.lo = N3.frac (-279973283967) (549755813888) := by simp only [q11EdgeEndpointPi082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082P03LogPositive.hi = N3.frac (-139986641983) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-559946567934 : Int) * 549755813888 = (-279973283967 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-559946567932 : Int) * 274877906944 = (-139986641983 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082P03LogY * q11EdgeEndpointPi082P03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P03LogY ^ 2))))) + ((q11EdgeEndpointPi082P03LogUp - q11EdgeEndpointPi082P03LogDown) / q11EdgeEndpointPi082P03LogDown)) + ((q11EdgeEndpointPi082P03LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082P03LogValue : QI := ⟨((-279973283967 : Rat) / 549755813888), ((-139986641983 : Rat) / 274877906944)⟩
theorem q11EdgeEndpointPi082P03LogValue_exact : logI q11EdgeEndpointPi082P03LogArgument = q11EdgeEndpointPi082P03LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P03LogArgument q11EdgeEndpointPi082P03LogK q11EdgeEndpointPi082P03LogPositive q11EdgeEndpointPi082P03LogValue q11EdgeEndpointPi082P03LogK_exact q11EdgeEndpointPi082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03LogArgument = N3.frac (938961) (1562500) := by simp only [q11EdgeEndpointPi082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (938961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P03LogPositive.lo = N3.frac (-279973283967) (549755813888) := by simp only [q11EdgeEndpointPi082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P03LogPositive.hi = N3.frac (-139986641983) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P03LogValue.lo = N3.frac (-279973283967) (549755813888) := by simp only [q11EdgeEndpointPi082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P03LogValue.hi = N3.frac (-139986641983) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-279973283967 : Int) * 549755813888 = (-279973283967 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P03LogPositive.lo = q11EdgeEndpointPi082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-139986641983 : Int) * 274877906944 = (-139986641983 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P03LogPositive.hi = q11EdgeEndpointPi082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P03AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P03AtanArgument = q11EdgeEndpointPi082P03AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P03AtanArgument = q11EdgeEndpointPi082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P03AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P03AtanMagnitude = q11EdgeEndpointPi082P03AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P03AtanMagnitude = q11EdgeEndpointPi082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P03AtanIndex_exact : atIdx q11EdgeEndpointPi082P03AtanReduced = q11EdgeEndpointPi082P03AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P03AtanIndex]
theorem q11EdgeEndpointPi082P03AtanRatio_exact : (q11EdgeEndpointPi082P03AtanReduced - (q11EdgeEndpointPi082P03AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P03AtanReduced * ((q11EdgeEndpointPi082P03AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P03AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P03AtanReduced - ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P03AtanReduced * ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P03AtanReduced * ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P03AtanReduced - ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P03AtanReduced * ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P03AtanReduced - ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P03AtanReduced * ((q11EdgeEndpointPi082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P03AtanDown_exact : rdn q11EdgeEndpointPi082P03AtanRatio = q11EdgeEndpointPi082P03AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P03AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P03AtanRatio) = q11EdgeEndpointPi082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P03AtanUp_exact : rup q11EdgeEndpointPi082P03AtanRatio = q11EdgeEndpointPi082P03AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P03AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P03AtanRatio) = q11EdgeEndpointPi082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P03AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P03AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P03AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P03AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P03AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P03AtanH6_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P03AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P03AtanH5_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P03AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH6)) = q11EdgeEndpointPi082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P03AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P03AtanH6 q11EdgeEndpointPi082P03AtanH5 q11EdgeEndpointPi082P03AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P03AtanH4_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P03AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH5)) = q11EdgeEndpointPi082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P03AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P03AtanH5 q11EdgeEndpointPi082P03AtanH4 q11EdgeEndpointPi082P03AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P03AtanH3_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P03AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH4)) = q11EdgeEndpointPi082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P03AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P03AtanH4 q11EdgeEndpointPi082P03AtanH3 q11EdgeEndpointPi082P03AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P03AtanH2_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P03AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH3)) = q11EdgeEndpointPi082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P03AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P03AtanH3 q11EdgeEndpointPi082P03AtanH2 q11EdgeEndpointPi082P03AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P03AtanH1_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P03AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH2)) = q11EdgeEndpointPi082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P03AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P03AtanH2 q11EdgeEndpointPi082P03AtanH1 q11EdgeEndpointPi082P03AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P03AtanH0_exact : hsum (-q11EdgeEndpointPi082P03AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P03AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P03AtanDown ^ 2)) * q11EdgeEndpointPi082P03AtanH1)) = q11EdgeEndpointPi082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P03AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P03AtanH1 q11EdgeEndpointPi082P03AtanH0 q11EdgeEndpointPi082P03AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P03AtanP0_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P03AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P03AtanP1_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P03AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03AtanP0 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03AtanP0 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = q11EdgeEndpointPi082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03AtanDown ^ 2) 0 q11EdgeEndpointPi082P03AtanP0 q11EdgeEndpointPi082P03AtanP1 q11EdgeEndpointPi082P03AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P03AtanP2_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P03AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03AtanP1 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03AtanP1 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = q11EdgeEndpointPi082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03AtanDown ^ 2) 1 q11EdgeEndpointPi082P03AtanP1 q11EdgeEndpointPi082P03AtanP2 q11EdgeEndpointPi082P03AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P03AtanP3_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P03AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03AtanP2 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03AtanP2 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = q11EdgeEndpointPi082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03AtanDown ^ 2) 2 q11EdgeEndpointPi082P03AtanP2 q11EdgeEndpointPi082P03AtanP3 q11EdgeEndpointPi082P03AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P03AtanP4_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P03AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03AtanP3 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03AtanP3 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = q11EdgeEndpointPi082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03AtanDown ^ 2) 3 q11EdgeEndpointPi082P03AtanP3 q11EdgeEndpointPi082P03AtanP4 q11EdgeEndpointPi082P03AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P03AtanP5_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P03AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03AtanP4 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03AtanP4 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = q11EdgeEndpointPi082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03AtanDown ^ 2) 4 q11EdgeEndpointPi082P03AtanP4 q11EdgeEndpointPi082P03AtanP5 q11EdgeEndpointPi082P03AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P03AtanP6_exact : (q11EdgeEndpointPi082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P03AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanDown) := pow_two q11EdgeEndpointPi082P03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P03AtanP5 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P03AtanP5 * (q11EdgeEndpointPi082P03AtanDown ^ 2)) = q11EdgeEndpointPi082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P03AtanDown ^ 2) 5 q11EdgeEndpointPi082P03AtanP5 q11EdgeEndpointPi082P03AtanP6 q11EdgeEndpointPi082P03AtanP5_exact hBridge19
def q11EdgeEndpointPi082P03AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P03AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P03AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P03AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P03AtanSeries_exact : atser q11EdgeEndpointPi082P03AtanRatio = q11EdgeEndpointPi082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P03AtanRatio q11EdgeEndpointPi082P03AtanDown q11EdgeEndpointPi082P03AtanUp q11EdgeEndpointPi082P03AtanH0 q11EdgeEndpointPi082P03AtanP6 q11EdgeEndpointPi082P03AtanSeries
    q11EdgeEndpointPi082P03AtanDown_exact q11EdgeEndpointPi082P03AtanUp_exact q11EdgeEndpointPi082P03AtanH0_exact q11EdgeEndpointPi082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanH0) - ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanH0) + ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P03AtanUp - q11EdgeEndpointPi082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanH0) + ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P03AtanUp - q11EdgeEndpointPi082P03AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanH0) - ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanH0) + ((q11EdgeEndpointPi082P03AtanDown * q11EdgeEndpointPi082P03AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P03AtanUp - q11EdgeEndpointPi082P03AtanDown)) = q11EdgeEndpointPi082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P03AtanShifted_exact : atanS q11EdgeEndpointPi082P03AtanReduced = q11EdgeEndpointPi082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P03AtanReduced q11EdgeEndpointPi082P03AtanRatio q11EdgeEndpointPi082P03AtanIndex q11EdgeEndpointPi082P03AtanSeries q11EdgeEndpointPi082P03AtanShifted
    q11EdgeEndpointPi082P03AtanIndex_exact q11EdgeEndpointPi082P03AtanRatio_exact q11EdgeEndpointPi082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P03AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P03AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P03AtanSeries.lo) = q11EdgeEndpointPi082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P03AtanSeries.hi) = q11EdgeEndpointPi082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P03AtanPositive_exact : atanP q11EdgeEndpointPi082P03AtanMagnitude = q11EdgeEndpointPi082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P03AtanMagnitude q11EdgeEndpointPi082P03AtanReduced q11EdgeEndpointPi082P03AtanShifted q11EdgeEndpointPi082P03AtanPositive
    q11EdgeEndpointPi082P03AtanReduced_exact q11EdgeEndpointPi082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P03AtanShifted.lo = q11EdgeEndpointPi082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P03AtanShifted.hi = q11EdgeEndpointPi082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P03AtanValue_exact : atanI q11EdgeEndpointPi082P03AtanArgument = q11EdgeEndpointPi082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P03AtanArgument q11EdgeEndpointPi082P03AtanMagnitude q11EdgeEndpointPi082P03AtanPositive q11EdgeEndpointPi082P03AtanValue
    q11EdgeEndpointPi082P03AtanMagnitude_exact q11EdgeEndpointPi082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P03AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P03AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P03AtanPositive.lo) = q11EdgeEndpointPi082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P03AtanPositive.hi) = q11EdgeEndpointPi082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P03 : EV := ⟨⟨((534688351791 : Rat) / 549755813888), ((33418021987 : Rat) / 34359738368)⟩, ⟨((-279973283967 : Rat) / 1099511627776), ((-139986641983 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P03AtU_exact : edge q11EdgeEndpointPi082P03U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P03 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P03U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P03LogArgument q11EdgeEndpointPi082P03AtanArgument q11EdgeEndpointPi082P03LogValue q11EdgeEndpointPi082P03AtanValue q11EdgeEndpointPi082P03
    q11EdgeEndpointPi082P03LogArgument_exact q11EdgeEndpointPi082P03AtanArgument_exact q11EdgeEndpointPi082P03LogValue_exact q11EdgeEndpointPi082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P03U = N3.frac (-969) (1250) := by simp only [q11EdgeEndpointPi082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-969 : Int) * 1 < (0 : Int) * 1250 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P03LogValue.lo = N3.frac (-279973283967) (549755813888) := by simp only [q11EdgeEndpointPi082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P03LogValue.hi = N3.frac (-139986641983) (274877906944) := by simp only [q11EdgeEndpointPi082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-279973283967 : Int) * (1099511627776 : Int) = (-279973283967 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) = N3.frac (-279973283967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-139986641983 : Int) * (549755813888 : Int) = (-139986641983 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) = N3.frac (-139986641983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-139986641983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-689742455871 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) - (1 : Rat)) = N3.frac (-689742455871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-969 : Int) * (-689742455871 : Int) * (687194767360000 : Int) = (668360439738999 : Int) * 1250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) - (1 : Rat))) = N3.frac (668360439738999) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((668360439738999 : Int) * 1 + (0 : Int) * 687194767360000) * (687194767360000 : Int) = (668360439738999 : Int) * 687194767360000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.lo)) = N3.frac (668360439738999) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-279973283967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1379484911743 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1379484911743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-969 : Int) * (-1379484911743 : Int) * (1374389534720000 : Int) = (1336720879478967 : Int) * 1250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) - (1 : Rat))) = N3.frac (1336720879478967) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1336720879478967 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (1336720879478967 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.hi)) = N3.frac (1336720879478967) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687194767360000 : Nat) := by decide +kernel
  have hInt79 : (1069376703582 : Int) * 687194767360000 ≤ (668360439738999 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (668360439738999 : Int) * 1099511627776 < ((1069376703582 : Int)+1) * 687194767360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.lo))) = N3.frac (1069376703582) 1099511627776 := root129_rdn_cert (1069376703582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt83 : ((1069376703584 : Int)-1) * 1374389534720000 < (1336720879478967 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1336720879478967 : Int) * 1099511627776 ≤ (1069376703584 : Int) * 1374389534720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.hi))) = N3.frac (1069376703584) 1099511627776 := root129_rup_cert (1069376703584 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P03.g.lo = N3.frac (534688351791) (549755813888) := by simp only [q11EdgeEndpointPi082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1069376703582 : Int) * 549755813888 = (534688351791 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.lo))) = q11EdgeEndpointPi082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P03.g.hi = N3.frac (33418021987) (34359738368) := by simp only [q11EdgeEndpointPi082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1069376703584 : Int) * 34359738368 = (33418021987 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P03AtanValue.hi))) = q11EdgeEndpointPi082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P03.l.lo = N3.frac (-279973283967) (1099511627776) := by simp only [q11EdgeEndpointPi082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-279973283967 : Int) * 1099511627776 = (-279973283967 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.lo) = q11EdgeEndpointPi082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P03.l.hi = N3.frac (-139986641983) (549755813888) := by simp only [q11EdgeEndpointPi082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-139986641983 : Int) * 549755813888 = (-139986641983 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P03LogValue.hi) = q11EdgeEndpointPi082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P03.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P03AtanValue.lo = q11EdgeEndpointPi082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P03.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P03AtanValue.hi = q11EdgeEndpointPi082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P03_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 3) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P03 := by
  rw [q11EdgeEndpointPi082P03U_exact]
  exact q11EdgeEndpointPi082P03AtU_exact

end Li2Lean.P0.Q11Data
end
