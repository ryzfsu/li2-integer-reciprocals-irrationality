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

def q11EdgeEndpointPi082P08U : Rat := ((-7001 : Rat) / 5000)
def q11EdgeEndpointPi082P08LogArgument : Rat := ((49014001 : Rat) / 25000000)
def q11EdgeEndpointPi082P08AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P08U_exact : q11EdgeEndpointPi082X - pinnedEdge 8 = q11EdgeEndpointPi082P08U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 32 - (40 : Int) * 5000) * (5000 : Int) = (-7001 : Int) * 5000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X - pinnedEdge 8) = N3.frac (-7001) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082P08U = N3.frac (-7001) (5000) := by simp only [q11EdgeEndpointPi082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-7001 : Int) * 5000 = (-7001 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X - pinnedEdge 8) = q11EdgeEndpointPi082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082P08LogArgument_exact : q11EdgeEndpointPi082P08U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082P08LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082P08U = N3.frac (-7001) (5000) := by simp only [q11EdgeEndpointPi082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-7001 : Int) * (-7001 : Int) * (25000000 : Int) = (49014001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08U * q11EdgeEndpointPi082P08U) = N3.frac (49014001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08U ^ 2) = (q11EdgeEndpointPi082P08U * q11EdgeEndpointPi082P08U) := pow_two q11EdgeEndpointPi082P08U
  have hBridge8 : (q11EdgeEndpointPi082P08U ^ 2) = N3.frac (49014001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49014001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (49014001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082P08U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (49014001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082P08LogArgument = N3.frac (49014001) (25000000) := by simp only [q11EdgeEndpointPi082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49014001 : Int) * 25000000 = (49014001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082P08U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082P08AtanArgument_exact : q11EdgeEndpointPi082P08U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P08AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082P08U = N3.frac (-7001) (5000) := by simp only [q11EdgeEndpointPi082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082P08U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082P08U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082P08AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082P08U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082P08AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082P08LogK : Int := 1
def q11EdgeEndpointPi082P08LogDown : Rat := ((538914640233 : Rat) / 549755813888)
def q11EdgeEndpointPi082P08LogUp : Rat := ((1077829280467 : Rat) / 1099511627776)
def q11EdgeEndpointPi082P08LogY : Rat := ((-10841173655 : Rat) / 1088670454121)
theorem q11EdgeEndpointPi082P08LogK_exact : logRed q11EdgeEndpointPi082P08LogArgument = q11EdgeEndpointPi082P08LogK := by
  have hBridge1 : q11EdgeEndpointPi082P08LogArgument = N3.frac (49014001) (25000000) := by simp only [q11EdgeEndpointPi082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3013999 : Int) * 49014001 + (5909126 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082P08LogArgument.num = (49014001 : Int) ∧ q11EdgeEndpointPi082P08LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-3013999) (5909126) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 25 ≤ 49014001 := by decide +kernel
  have hInt6 : (49014001 : Nat) < 2 ^ (25 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 49014001 = 25 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49014001 : Int) * 1 * (50000000 : Int) = (49014001 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P08LogArgument / pow2z (1 : Int)) = N3.frac (49014001) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (49014001 : Int) * 3 ≤ (4 : Int) * 50000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (50000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 50000000 ≤ (49014001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (25 : Int) - 24 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49014001 : Int) - (Nat.log2 25000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082P08LogDown_exact : rdn (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK) = q11EdgeEndpointPi082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpointPi082P08LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogArgument = N3.frac (49014001) (25000000) := by simp only [q11EdgeEndpointPi082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49014001 : Int) * 1 * (50000000 : Int) = (49014001 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK) = N3.frac (49014001) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : (1077829280466 : Int) * 50000000 ≤ (49014001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (49014001 : Int) * 1099511627776 < ((1077829280466 : Int)+1) * 50000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK)) = N3.frac (1077829280466) 1099511627776 := root129_rdn_cert (1077829280466 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P08LogDown = N3.frac (538914640233) (549755813888) := by simp only [q11EdgeEndpointPi082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1077829280466 : Int) * 549755813888 = (538914640233 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK)) = q11EdgeEndpointPi082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P08LogUp_exact : rup (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK) = q11EdgeEndpointPi082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpointPi082P08LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogArgument = N3.frac (49014001) (25000000) := by simp only [q11EdgeEndpointPi082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49014001 : Int) * 1 * (50000000 : Int) = (49014001 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK) = N3.frac (49014001) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : ((1077829280467 : Int)-1) * 50000000 < (49014001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (49014001 : Int) * 1099511627776 ≤ (1077829280467 : Int) * 50000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK)) = N3.frac (1077829280467) 1099511627776 := root129_rup_cert (1077829280467 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082P08LogUp = N3.frac (1077829280467) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1077829280467 : Int) * 1099511627776 = (1077829280467 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082P08LogArgument / pow2z q11EdgeEndpointPi082P08LogK)) = q11EdgeEndpointPi082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082P08LogY_exact : logCoordinate q11EdgeEndpointPi082P08LogDown = q11EdgeEndpointPi082P08LogY := by
  have hBridge1 : q11EdgeEndpointPi082P08LogDown = N3.frac (538914640233) (549755813888) := by simp only [q11EdgeEndpointPi082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((538914640233 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10841173655 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082P08LogDown - (1 : Rat)) = N3.frac (-10841173655) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((538914640233 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1088670454121 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082P08LogDown + (1 : Rat)) = N3.frac (1088670454121) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-10841173655 : Int) * 549755813888 * (1088670454121 : Int) = (-10841173655 : Int) * 549755813888 * (1088670454121 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082P08LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P08LogDown + (1 : Rat))) = N3.frac (-10841173655) (1088670454121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082P08LogDown = ((q11EdgeEndpointPi082P08LogDown - (1 : Rat)) / (q11EdgeEndpointPi082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082P08LogDown = N3.frac (-10841173655) (1088670454121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-10841173655 : Int) * 1088670454121 = (-10841173655 : Int) * 1088670454121 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082P08LogDown = q11EdgeEndpointPi082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082P08LogH0 : Rat := ((1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068 : Rat) / 1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293)
def q11EdgeEndpointPi082P08LogH1 : Rat := ((455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231 : Rat) / 1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573)
def q11EdgeEndpointPi082P08LogH2 : Rat := ((1153832101273794272801989851989136822179606588261916716636453406313391794528 : Rat) / 5768751860559591763565450322781866850844724192699924524723194095455199998265)
def q11EdgeEndpointPi082P08LogH3 : Rat := ((139076719736536003847306447774280069746810241389519 : Rat) / 973461950339239846604759898063059702130364698472533)
def q11EdgeEndpointPi082P08LogH4 : Rat := ((13038294713852228819240276 : Rat) / 117335132409926412222381459)
def q11EdgeEndpointPi082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P08LogP1 : Rat := ((117531046217866059025 : Rat) / 1185203357676024365882641)
def q11EdgeEndpointPi082P08LogP2 : Rat := ((13813546825066167657677599975084783950625 : Rat) / 1404706999046522145172813705718700868874985134881)
def q11EdgeEndpointPi082P08LogP3 : Rat := ((1623520610329508711952685288279422586993128673316238935640625 : Rat) / 1664863451820950003914992878147724920878708280721478939314053130001500721)
def q11EdgeEndpointPi082P08LogP4 : Rat := ((190814075888295600700264574177827532948862229818213019701904990787033582437890625 : Rat) / 1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161)
def q11EdgeEndpointPi082P08LogP5 : Rat := ((22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625 : Rat) / 2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201)
def q11EdgeEndpointPi082P08LogP6 : Rat := ((2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625 : Rat) / 2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841)
theorem q11EdgeEndpointPi082P08LogH6_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 6 0 = q11EdgeEndpointPi082P08LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082P08LogH5_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 5 1 = q11EdgeEndpointPi082P08LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117531046217866059025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1185203357676024365882641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH6)) = q11EdgeEndpointPi082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 5 0 q11EdgeEndpointPi082P08LogH6 q11EdgeEndpointPi082P08LogH5 q11EdgeEndpointPi082P08LogH6_exact hBridge32
theorem q11EdgeEndpointPi082P08LogH4_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 4 2 = q11EdgeEndpointPi082P08LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH4 = N3.frac (13038294713852228819240276) (117335132409926412222381459) := by simp only [q11EdgeEndpointPi082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13037236934436268024709051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117531046217866059025 : Int) * (1 : Int) * (13037236934436268024709051 : Int) = (117531046217866059025 : Int) * 1185203357676024365882641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH5) = N3.frac (117531046217866059025) (13037236934436268024709051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13037236934436268024709051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (117335132409926412222381459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13037236934436268024709051 + (117531046217866059025 : Int) * 9) * (117335132409926412222381459 : Int) = (13038294713852228819240276 : Int) * 9 * 13037236934436268024709051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH5)) = N3.frac (13038294713852228819240276) (117335132409926412222381459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117335132409926412222381459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (117335132409926412222381459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13038294713852228819240276 : Int) * 117335132409926412222381459 = (13038294713852228819240276 : Int) * 117335132409926412222381459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH5)) = q11EdgeEndpointPi082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 4 1 q11EdgeEndpointPi082P08LogH5 q11EdgeEndpointPi082P08LogH4 q11EdgeEndpointPi082P08LogH5_exact hBridge32
theorem q11EdgeEndpointPi082P08LogH3_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 3 3 = q11EdgeEndpointPi082P08LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH3 = N3.frac (139076719736536003847306447774280069746810241389519) (973461950339239846604759898063059702130364698472533) := by simp only [q11EdgeEndpointPi082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P08LogH4 = N3.frac (13038294713852228819240276) (117335132409926412222381459) := by simp only [q11EdgeEndpointPi082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (117335132409926412222381459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139065992905605692372108556866151386018623528353219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117531046217866059025 : Int) * (13038294713852228819240276 : Int) * (139065992905605692372108556866151386018623528353219 : Int) = (1532404418615925028270129732669104026673290900 : Int) * 1185203357676024365882641 * 117335132409926412222381459 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH4) = N3.frac (1532404418615925028270129732669104026673290900) (139065992905605692372108556866151386018623528353219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139065992905605692372108556866151386018623528353219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (973461950339239846604759898063059702130364698472533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 139065992905605692372108556866151386018623528353219 + (1532404418615925028270129732669104026673290900 : Int) * 7) * (973461950339239846604759898063059702130364698472533 : Int) = (139076719736536003847306447774280069746810241389519 : Int) * 7 * 139065992905605692372108556866151386018623528353219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH4)) = N3.frac (139076719736536003847306447774280069746810241389519) (973461950339239846604759898063059702130364698472533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (973461950339239846604759898063059702130364698472533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (973461950339239846604759898063059702130364698472533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (139076719736536003847306447774280069746810241389519 : Int) * 973461950339239846604759898063059702130364698472533 = (139076719736536003847306447774280069746810241389519 : Int) * 973461950339239846604759898063059702130364698472533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH4)) = q11EdgeEndpointPi082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 3 2 q11EdgeEndpointPi082P08LogH4 q11EdgeEndpointPi082P08LogH3 q11EdgeEndpointPi082P08LogH4_exact hBridge32
theorem q11EdgeEndpointPi082P08LogH2_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 2 4 = q11EdgeEndpointPi082P08LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH2 = N3.frac (1153832101273794272801989851989136822179606588261916716636453406313391794528) (5768751860559591763565450322781866850844724192699924524723194095455199998265) := by simp only [q11EdgeEndpointPi082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P08LogH3 = N3.frac (139076719736536003847306447774280069746810241389519) (973461950339239846604759898063059702130364698472533) := by simp only [q11EdgeEndpointPi082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (973461950339239846604759898063059702130364698472533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1153750372111918352713090064556373370168944838539984904944638819091039999653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117531046217866059025 : Int) * (139076719736536003847306447774280069746810241389519 : Int) * (1153750372111918352713090064556373370168944838539984904944638819091039999653 : Int) = (16345832375184017779957486552690402132349944386362338362917444470358975 : Int) * 1185203357676024365882641 * 973461950339239846604759898063059702130364698472533 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH3) = N3.frac (16345832375184017779957486552690402132349944386362338362917444470358975) (1153750372111918352713090064556373370168944838539984904944638819091039999653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1153750372111918352713090064556373370168944838539984904944638819091039999653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5768751860559591763565450322781866850844724192699924524723194095455199998265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1153750372111918352713090064556373370168944838539984904944638819091039999653 + (16345832375184017779957486552690402132349944386362338362917444470358975 : Int) * 5) * (5768751860559591763565450322781866850844724192699924524723194095455199998265 : Int) = (1153832101273794272801989851989136822179606588261916716636453406313391794528 : Int) * 5 * 1153750372111918352713090064556373370168944838539984904944638819091039999653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH3)) = N3.frac (1153832101273794272801989851989136822179606588261916716636453406313391794528) (5768751860559591763565450322781866850844724192699924524723194095455199998265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5768751860559591763565450322781866850844724192699924524723194095455199998265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5768751860559591763565450322781866850844724192699924524723194095455199998265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1153832101273794272801989851989136822179606588261916716636453406313391794528 : Int) * 5768751860559591763565450322781866850844724192699924524723194095455199998265 = (1153832101273794272801989851989136822179606588261916716636453406313391794528 : Int) * 5768751860559591763565450322781866850844724192699924524723194095455199998265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH3)) = q11EdgeEndpointPi082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 2 3 q11EdgeEndpointPi082P08LogH3 q11EdgeEndpointPi082P08LogH2 q11EdgeEndpointPi082P08LogH3_exact hBridge32
theorem q11EdgeEndpointPi082P08LogH1_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 1 5 = q11EdgeEndpointPi082P08LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH1 = N3.frac (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231) (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573) := by simp only [q11EdgeEndpointPi082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P08LogH2 = N3.frac (1153832101273794272801989851989136822179606588261916716636453406313391794528) (5768751860559591763565450322781866850844724192699924524723194095455199998265) := by simp only [q11EdgeEndpointPi082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5768751860559591763565450322781866850844724192699924524723194095455199998265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117531046217866059025 : Int) * (1153832101273794272801989851989136822179606588261916716636453406313391794528 : Int) * (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) = (27122218804493565190456691781930740915760291749339498356143518024125539741045728128517584003040 : Int) * 1185203357676024365882641 * 5768751860559591763565450322781866850844724192699924524723194095455199998265 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH2) = N3.frac (27122218804493565190456691781930740915760291749339498356143518024125539741045728128517584003040) (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 + (27122218804493565190456691781930740915760291749339498356143518024125539741045728128517584003040 : Int) * 3) * (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) = (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231 : Int) * 3 * 1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH2)) = N3.frac (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231) (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231 : Int) * 1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 = (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231 : Int) * 1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH2)) = q11EdgeEndpointPi082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 1 4 q11EdgeEndpointPi082P08LogH2 q11EdgeEndpointPi082P08LogH1 q11EdgeEndpointPi082P08LogH2_exact hBridge32
theorem q11EdgeEndpointPi082P08LogH0_exact : hsum (q11EdgeEndpointPi082P08LogY ^ 2) 0 6 = q11EdgeEndpointPi082P08LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge8 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082P08LogH0 = N3.frac (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068) (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293) := by simp only [q11EdgeEndpointPi082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082P08LogH1 = N3.frac (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231) (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573) := by simp only [q11EdgeEndpointPi082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117531046217866059025 : Int) * (455836727201140551911618822648951563709650067534044643859362907267281435714949572393913244810244231 : Int) * (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) = (53574967452478052773356370309317591084668300964779577178955805960773651669548919805469294309872889529453570555711734775 : Int) * 1185203357676024365882641 * 1367428814947008175039285097871508898906202921726885913083020291247771930525625579997354181678723573 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH1) = N3.frac (53574967452478052773356370309317591084668300964779577178955805960773651669548919805469294309872889529453570555711734775) (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 + (53574967452478052773356370309317591084668300964779577178955805960773651669548919805469294309872889529453570555711734775 : Int) * 1) * (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) = (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068 : Int) * 1 * 1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH1)) = N3.frac (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068) (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068 : Int) * 1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 = (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068 : Int) * 1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082P08LogY ^ 2) * q11EdgeEndpointPi082P08LogH1)) = q11EdgeEndpointPi082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 0 5 q11EdgeEndpointPi082P08LogH1 q11EdgeEndpointPi082P08LogH0 q11EdgeEndpointPi082P08LogH1_exact hBridge32
theorem q11EdgeEndpointPi082P08LogP0_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P08LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P08LogP1_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P08LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP1 = N3.frac (117531046217866059025) (1185203357676024365882641) := by simp only [q11EdgeEndpointPi082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge10 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117531046217866059025 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1 * 1185203357676024365882641 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogP0 * (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117531046217866059025 : Int) * 1185203357676024365882641 = (117531046217866059025 : Int) * 1185203357676024365882641 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08LogP0 * (q11EdgeEndpointPi082P08LogY ^ 2)) = q11EdgeEndpointPi082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 0 q11EdgeEndpointPi082P08LogP0 q11EdgeEndpointPi082P08LogP1 q11EdgeEndpointPi082P08LogP0_exact hBridge19
theorem q11EdgeEndpointPi082P08LogP2_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P08LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP2 = N3.frac (13813546825066167657677599975084783950625) (1404706999046522145172813705718700868874985134881) := by simp only [q11EdgeEndpointPi082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08LogP1 = N3.frac (117531046217866059025) (1185203357676024365882641) := by simp only [q11EdgeEndpointPi082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge10 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge9.trans hBridge8
  have hInt11 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1404706999046522145172813705718700868874985134881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117531046217866059025 : Int) * (117531046217866059025 : Int) * (1404706999046522145172813705718700868874985134881 : Int) = (13813546825066167657677599975084783950625 : Int) * 1185203357676024365882641 * 1185203357676024365882641 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogP1 * (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (13813546825066167657677599975084783950625) (1404706999046522145172813705718700868874985134881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1404706999046522145172813705718700868874985134881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1404706999046522145172813705718700868874985134881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13813546825066167657677599975084783950625 : Int) * 1404706999046522145172813705718700868874985134881 = (13813546825066167657677599975084783950625 : Int) * 1404706999046522145172813705718700868874985134881 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08LogP1 * (q11EdgeEndpointPi082P08LogY ^ 2)) = q11EdgeEndpointPi082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 1 q11EdgeEndpointPi082P08LogP1 q11EdgeEndpointPi082P08LogP2 q11EdgeEndpointPi082P08LogP1_exact hBridge19
theorem q11EdgeEndpointPi082P08LogP3_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P08LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP3 = N3.frac (1623520610329508711952685288279422586993128673316238935640625) (1664863451820950003914992878147724920878708280721478939314053130001500721) := by simp only [q11EdgeEndpointPi082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08LogP2 = N3.frac (13813546825066167657677599975084783950625) (1404706999046522145172813705718700868874985134881) := by simp only [q11EdgeEndpointPi082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge10 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge9.trans hBridge8
  have hInt11 : (1404706999046522145172813705718700868874985134881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664863451820950003914992878147724920878708280721478939314053130001500721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13813546825066167657677599975084783950625 : Int) * (117531046217866059025 : Int) * (1664863451820950003914992878147724920878708280721478939314053130001500721 : Int) = (1623520610329508711952685288279422586993128673316238935640625 : Int) * 1404706999046522145172813705718700868874985134881 * 1185203357676024365882641 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogP2 * (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (1623520610329508711952685288279422586993128673316238935640625) (1664863451820950003914992878147724920878708280721478939314053130001500721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1664863451820950003914992878147724920878708280721478939314053130001500721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1664863451820950003914992878147724920878708280721478939314053130001500721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1623520610329508711952685288279422586993128673316238935640625 : Int) * 1664863451820950003914992878147724920878708280721478939314053130001500721 = (1623520610329508711952685288279422586993128673316238935640625 : Int) * 1664863451820950003914992878147724920878708280721478939314053130001500721 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08LogP2 * (q11EdgeEndpointPi082P08LogY ^ 2)) = q11EdgeEndpointPi082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 2 q11EdgeEndpointPi082P08LogP2 q11EdgeEndpointPi082P08LogP3 q11EdgeEndpointPi082P08LogP2_exact hBridge19
theorem q11EdgeEndpointPi082P08LogP4_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P08LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP4 = N3.frac (190814075888295600700264574177827532948862229818213019701904990787033582437890625) (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161) := by simp only [q11EdgeEndpointPi082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08LogP3 = N3.frac (1623520610329508711952685288279422586993128673316238935640625) (1664863451820950003914992878147724920878708280721478939314053130001500721) := by simp only [q11EdgeEndpointPi082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge10 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge9.trans hBridge8
  have hInt11 : (1664863451820950003914992878147724920878708280721478939314053130001500721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1623520610329508711952685288279422586993128673316238935640625 : Int) * (117531046217866059025 : Int) * (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 : Int) = (190814075888295600700264574177827532948862229818213019701904990787033582437890625 : Int) * 1664863451820950003914992878147724920878708280721478939314053130001500721 * 1185203357676024365882641 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogP3 * (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (190814075888295600700264574177827532948862229818213019701904990787033582437890625) (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (190814075888295600700264574177827532948862229818213019701904990787033582437890625 : Int) * 1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 = (190814075888295600700264574177827532948862229818213019701904990787033582437890625 : Int) * 1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08LogP3 * (q11EdgeEndpointPi082P08LogY ^ 2)) = q11EdgeEndpointPi082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 3 q11EdgeEndpointPi082P08LogP3 q11EdgeEndpointPi082P08LogP4 q11EdgeEndpointPi082P08LogP3_exact hBridge19
theorem q11EdgeEndpointPi082P08LogP5_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P08LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP5 = N3.frac (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625) (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201) := by simp only [q11EdgeEndpointPi082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08LogP4 = N3.frac (190814075888295600700264574177827532948862229818213019701904990787033582437890625) (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161) := by simp only [q11EdgeEndpointPi082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge10 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge9.trans hBridge8
  have hInt11 : (1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (190814075888295600700264574177827532948862229818213019701904990787033582437890625 : Int) * (117531046217866059025 : Int) * (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 : Int) = (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625 : Int) * 1973201753170285966867655263883851224972875788927685300264098544369079264827742539678721762884161 * 1185203357676024365882641 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogP4 * (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625) (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625 : Int) * 2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 = (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625 : Int) * 2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08LogP4 * (q11EdgeEndpointPi082P08LogY ^ 2)) = q11EdgeEndpointPi082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 4 q11EdgeEndpointPi082P08LogP4 q11EdgeEndpointPi082P08LogP5 q11EdgeEndpointPi082P08LogP4_exact hBridge19
theorem q11EdgeEndpointPi082P08LogP6_exact : (q11EdgeEndpointPi082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P08LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082P08LogP6 = N3.frac (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625) (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841) := by simp only [q11EdgeEndpointPi082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08LogP5 = N3.frac (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625) (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201) := by simp only [q11EdgeEndpointPi082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge10 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge9.trans hBridge8
  have hInt11 : (2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22426577972246671827780666528676333006022306520133916924551414530219140808802454865914432302744140625 : Int) * (117531046217866059025 : Int) * (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 : Int) = (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625 : Int) * 2338645343229640784526993869713953394814436686867582874607559126610838823537867823699236710995884306058489164096603749201 * 1185203357676024365882641 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08LogP5 * (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625) (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625 : Int) * 2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 = (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625 : Int) * 2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08LogP5 * (q11EdgeEndpointPi082P08LogY ^ 2)) = q11EdgeEndpointPi082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08LogY ^ 2) 5 q11EdgeEndpointPi082P08LogP5 q11EdgeEndpointPi082P08LogP6 q11EdgeEndpointPi082P08LogP5_exact hBridge19
def q11EdgeEndpointPi082P08LogPositive : QI := ⟨((740224396919 : Rat) / 1099511627776), ((740224396921 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P08LogPositive_exact : logPos q11EdgeEndpointPi082P08LogArgument q11EdgeEndpointPi082P08LogK = q11EdgeEndpointPi082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082P08LogArgument q11EdgeEndpointPi082P08LogK q11EdgeEndpointPi082P08LogDown q11EdgeEndpointPi082P08LogUp q11EdgeEndpointPi082P08LogY q11EdgeEndpointPi082P08LogH0 q11EdgeEndpointPi082P08LogP6 q11EdgeEndpointPi082P08LogPositive
    q11EdgeEndpointPi082P08LogDown_exact q11EdgeEndpointPi082P08LogUp_exact q11EdgeEndpointPi082P08LogY_exact q11EdgeEndpointPi082P08LogH0_exact q11EdgeEndpointPi082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08LogDown = N3.frac (538914640233) (549755813888) := by simp only [q11EdgeEndpointPi082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P08LogUp = N3.frac (1077829280467) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P08LogY = N3.frac (-10841173655) (1088670454121) := by simp only [q11EdgeEndpointPi082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P08LogH0 = N3.frac (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068) (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293) := by simp only [q11EdgeEndpointPi082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082P08LogP6 = N3.frac (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625) (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841) := by simp only [q11EdgeEndpointPi082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (538914640233 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1088670454121 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-10841173655 : Int) * 1 < (0 : Int) * 1088670454121 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082P08LogY) = N3.frac (10841173655) (1088670454121) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10841173655) (1088670454121))
  have hInt18 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-10841173655 : Int) * (1620734797825593541729980108082079020197489292300199711680217430547272078363411950743376510014457696988062444289502109931068 : Int) * (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) = (-17570667391928575989341203471413487651393233812829519465506168992720878288070517156311251086114582453698955420526255467251608267613540 : Int) * 1088670454121 * 1620681222858141063677206751711769702606404623999234932103038474741311304711742401823571040720147824098532990718946398196293 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0) = N3.frac (-17570667391928575989341203471413487651393233812829519465506168992720878288070517156311251086114582453698955420526255467251608267613540) (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-17570667391928575989341203471413487651393233812829519465506168992720878288070517156311251086114582453698955420526255467251608267613540 : Int) * (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) = (-35141334783857151978682406942826975302786467625659038931012337985441756576141034312622502172229164907397910841052510934503216535227080 : Int) * 1 * 1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) = N3.frac (-35141334783857151978682406942826975302786467625659038931012337985441756576141034312622502172229164907397910841052510934503216535227080) (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3017544445600532109718400507764982382262601066032243596444188694190605025145180365947861915001351473524982455192332582646905677129526018537400968711263714761 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10841173655 : Int) * (2635819172164700470168051811983585742332565806454570829001769126105019178167804505394054846419919686696365360879150390625 : Int) * (3017544445600532109718400507764982382262601066032243596444188694190605025145180365947861915001351473524982455192332582646905677129526018537400968711263714761 : Int) = (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * 1088670454121 * 2771770313209168714906716016434914421103575224866634429885359898060094205036549074141071047226456535037535991082192745653369550254615712163519841 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) = N3.frac (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375) (3017544445600532109718400507764982382262601066032243596444188694190605025145180365947861915001351473524982455192332582646905677129526018537400968711263714761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1088670454121 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-10841173655 : Int) * (-10841173655 : Int) * (1185203357676024365882641 : Int) = (117531046217866059025 : Int) * 1088670454121 * 1088670454121 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) = N3.frac (117531046217866059025) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082P08LogY ^ 2) = (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogY) := pow_two q11EdgeEndpointPi082P08LogY
  have hBridge39 : (q11EdgeEndpointPi082P08LogY ^ 2) = N3.frac (117531046217866059025) (1185203357676024365882641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1185203357676024365882641 - (117531046217866059025 : Int) * 1) * (1185203357676024365882641 : Int) = (1185085826629806499823616 : Int) * 1 * 1185203357676024365882641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2)) = N3.frac (1185085826629806499823616) (1185203357676024365882641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3017544445600532109718400507764982382262601066032243596444188694190605025145180365947861915001351473524982455192332582646905677129526018537400968711263714761 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1185203357676024365882641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3017245209901102639970998078696383901905075083718226840625602536088337805761327886561533740728272267285822711226910065023976045641021938161673669424223092736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1185085826629806499823616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * 1185203357676024365882641 * (3017245209901102639970998078696383901905075083718226840625602536088337805761327886561533740728272267285822711226910065023976045641021938161673669424223092736 : Int) = (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * 3017544445600532109718400507764982382262601066032243596444188694190605025145180365947861915001351473524982455192332582646905677129526018537400968711263714761 * (1185085826629806499823616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))) = N3.frac (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375) (3017245209901102639970998078696383901905075083718226840625602536088337805761327886561533740728272267285822711226910065023976045641021938161673669424223092736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3017245209901102639970998078696383901905075083718226840625602536088337805761327886561533740728272267285822711226910065023976045641021938161673669424223092736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * (1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 : Int) = (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * 1 * 3017245209901102639970998078696383901905075083718226840625602536088337805761327886561533740728272267285822711226910065023976045641021938161673669424223092736 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2)))) = N3.frac (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375) (1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeEndpointPi082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpointPi082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeEndpointPi082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpointPi082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1077829280467 : Int) * 549755813888 - (538914640233 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082P08LogUp - q11EdgeEndpointPi082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1077829280466 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (538914640233 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1077829280466 : Int) = (1 : Int) * 1099511627776 * (538914640233 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P08LogUp - q11EdgeEndpointPi082P08LogDown) / q11EdgeEndpointPi082P08LogDown) = N3.frac (1) (1077829280466) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-35141334783857151978682406942826975302786467625659038931012337985441756576141034312622502172229164907397910841052510934503216535227080 : Int) * 1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 - (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * 1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453) * (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) = (-6940916296867020913002562403686985189499330240212442739054271879459951016578479634754015970381578843094880312926159383701150770746127122583595623548193177505 : Int) * 1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 * 1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) = N3.frac (-6940916296867020913002562403686985189499330240212442739054271879459951016578479634754015970381578843094880312926159383701150770746127122583595623548193177505) (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6940916296867020913002562403686985189499330240212442739054271879459951016578479634754015970381578843094880312926159383701150770746127122583595623548193177505 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008) * (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 : Int) = (111873248764463742597024032274006364706374092384056982453936265985378735267277266723320054553566834382922836009315299750370282104839987622649142881956753276432794147268062443 : Int) * 348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogK : Rat) * L2.lo)) = N3.frac (111873248764463742597024032274006364706374092384056982453936265985378735267277266723320054553566834382922836009315299750370282104839987622649142881956753276432794147268062443) (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-35141334783857151978682406942826975302786467625659038931012337985441756576141034312622502172229164907397910841052510934503216535227080 : Int) * 1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 + (28575373368615860058151996726751463042209430669489122225705489398322106677622553373068332794632704374628490134617612853626708984375 : Int) * 1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453) * (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) = (-6940916296867020913002549201864488888971983373989954979878346378702981712604011358817913945568293781475221955356408263391729692383684929246457248008642396255 : Int) * 1764387762874350037355342652542859616237083639332321348689181497860558566099563607594438343422707914535599938455895653603015595608773453 * 1508622604950551319985499039348191950952537541859113420312801268044168902880663943280766870364136133642911355613455032511988022820510969080836834712111546368 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) = N3.frac (-6940916296867020913002549201864488888971983373989954979878346378702981712604011358817913945568293781475221955356408263391729692383684929246457248008642396255) (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1077829280466 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6940916296867020913002549201864488888971983373989954979878346378702981712604011358817913945568293781475221955356408263391729692383684929246457248008642396255 : Int) * 1077829280466 + (1 : Int) * 348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008) * (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) = (-6940916296543693436138210583509392354634043180280839894508789921385322107171717257071128666656725145038360208297602300153001817370842409774771138512834691167 : Int) * 348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 * 1077829280466 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogUp - q11EdgeEndpointPi082P08LogDown) / q11EdgeEndpointPi082P08LogDown)) = N3.frac (-6940916296543693436138210583509392354634043180280839894508789921385322107171717257071128666656725145038360208297602300153001817370842409774771138512834691167) (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6940916296543693436138210583509392354634043180280839894508789921385322107171717257071128666656725145038360208297602300153001817370842409774771138512834691167 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008) * (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 : Int) = (111873248764617917152427190291127284024469269718852474237657960040098700300569569556210131343561211075196155850548873916868304888368312143389219766372807296454076967406277397 : Int) * 348491821743577354916650278089432340670036172169455200092257092918203016565433370897857147054115446871512523146708112510269233271538033857673308818497767211008 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogUp - q11EdgeEndpointPi082P08LogDown) / q11EdgeEndpointPi082P08LogDown)) + ((q11EdgeEndpointPi082P08LogK : Rat) * L2.hi)) = N3.frac (111873248764617917152427190291127284024469269718852474237657960040098700300569569556210131343561211075196155850548873916868304888368312143389219766372807296454076967406277397) (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (740224396919 : Int) * 166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 ≤ (111873248764463742597024032274006364706374092384056982453936265985378735267277266723320054553566834382922836009315299750370282104839987622649142881956753276432794147268062443 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (111873248764463742597024032274006364706374092384056982453936265985378735267277266723320054553566834382922836009315299750370282104839987622649142881956753276432794147268062443 : Int) * 1099511627776 < ((740224396919 : Int)+1) * 166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogK : Rat) * L2.lo))) = N3.frac (740224396919) 1099511627776 := root129_rdn_cert (740224396919 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((740224396921 : Int)-1) * 166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 < (111873248764617917152427190291127284024469269718852474237657960040098700300569569556210131343561211075196155850548873916868304888368312143389219766372807296454076967406277397 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (111873248764617917152427190291127284024469269718852474237657960040098700300569569556210131343561211075196155850548873916868304888368312143389219766372807296454076967406277397 : Int) * 1099511627776 ≤ (740224396921 : Int) * 166173849937237431963276995701519174895303808293082809492233797511197574885098157357147763754899714885479222844461494689116112361687676361881880196808704000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogUp - q11EdgeEndpointPi082P08LogDown) / q11EdgeEndpointPi082P08LogDown)) + ((q11EdgeEndpointPi082P08LogK : Rat) * L2.hi))) = N3.frac (740224396921) 1099511627776 := root129_rup_cert (740224396921 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082P08LogPositive.lo = N3.frac (740224396919) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082P08LogPositive.hi = N3.frac (740224396921) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (740224396919 : Int) * 1099511627776 = (740224396919 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (740224396921 : Int) * 1099511627776 = (740224396921 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082P08LogY * q11EdgeEndpointPi082P08LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082P08LogY) * q11EdgeEndpointPi082P08LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082P08LogY ^ 2))))) + ((q11EdgeEndpointPi082P08LogUp - q11EdgeEndpointPi082P08LogDown) / q11EdgeEndpointPi082P08LogDown)) + ((q11EdgeEndpointPi082P08LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082P08LogValue : QI := ⟨((740224396919 : Rat) / 1099511627776), ((740224396921 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082P08LogValue_exact : logI q11EdgeEndpointPi082P08LogArgument = q11EdgeEndpointPi082P08LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082P08LogArgument q11EdgeEndpointPi082P08LogK q11EdgeEndpointPi082P08LogPositive q11EdgeEndpointPi082P08LogValue q11EdgeEndpointPi082P08LogK_exact q11EdgeEndpointPi082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08LogArgument = N3.frac (49014001) (25000000) := by simp only [q11EdgeEndpointPi082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (49014001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P08LogPositive.lo = N3.frac (740224396919) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P08LogPositive.hi = N3.frac (740224396921) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P08LogValue.lo = N3.frac (740224396919) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P08LogValue.hi = N3.frac (740224396921) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (740224396919 : Int) * 1099511627776 = (740224396919 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P08LogPositive.lo = q11EdgeEndpointPi082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (740224396921 : Int) * 1099511627776 = (740224396921 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P08LogPositive.hi = q11EdgeEndpointPi082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082P08AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082P08AtanArgument = q11EdgeEndpointPi082P08AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P08AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P08AtanArgument = q11EdgeEndpointPi082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P08AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082P08AtanMagnitude = q11EdgeEndpointPi082P08AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082P08AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082P08AtanMagnitude = q11EdgeEndpointPi082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082P08AtanIndex_exact : atIdx q11EdgeEndpointPi082P08AtanReduced = q11EdgeEndpointPi082P08AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082P08AtanIndex]
theorem q11EdgeEndpointPi082P08AtanRatio_exact : (q11EdgeEndpointPi082P08AtanReduced - (q11EdgeEndpointPi082P08AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082P08AtanReduced * ((q11EdgeEndpointPi082P08AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082P08AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P08AtanReduced - ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082P08AtanReduced * ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082P08AtanReduced * ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P08AtanReduced - ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P08AtanReduced * ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082P08AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P08AtanReduced - ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082P08AtanReduced * ((q11EdgeEndpointPi082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082P08AtanDown_exact : rdn q11EdgeEndpointPi082P08AtanRatio = q11EdgeEndpointPi082P08AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082P08AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082P08AtanRatio) = q11EdgeEndpointPi082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082P08AtanUp_exact : rup q11EdgeEndpointPi082P08AtanRatio = q11EdgeEndpointPi082P08AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082P08AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082P08AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082P08AtanRatio) = q11EdgeEndpointPi082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082P08AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082P08AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082P08AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082P08AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082P08AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082P08AtanH6_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082P08AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082P08AtanH5_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082P08AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH6)) = q11EdgeEndpointPi082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P08AtanDown ^ 2) 5 0 q11EdgeEndpointPi082P08AtanH6 q11EdgeEndpointPi082P08AtanH5 q11EdgeEndpointPi082P08AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082P08AtanH4_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082P08AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH5)) = q11EdgeEndpointPi082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P08AtanDown ^ 2) 4 1 q11EdgeEndpointPi082P08AtanH5 q11EdgeEndpointPi082P08AtanH4 q11EdgeEndpointPi082P08AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082P08AtanH3_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082P08AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P08AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH4)) = q11EdgeEndpointPi082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P08AtanDown ^ 2) 3 2 q11EdgeEndpointPi082P08AtanH4 q11EdgeEndpointPi082P08AtanH3 q11EdgeEndpointPi082P08AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082P08AtanH2_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082P08AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P08AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH3)) = q11EdgeEndpointPi082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P08AtanDown ^ 2) 2 3 q11EdgeEndpointPi082P08AtanH3 q11EdgeEndpointPi082P08AtanH2 q11EdgeEndpointPi082P08AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082P08AtanH1_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082P08AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P08AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH2)) = q11EdgeEndpointPi082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P08AtanDown ^ 2) 1 4 q11EdgeEndpointPi082P08AtanH2 q11EdgeEndpointPi082P08AtanH1 q11EdgeEndpointPi082P08AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082P08AtanH0_exact : hsum (-q11EdgeEndpointPi082P08AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082P08AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082P08AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082P08AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082P08AtanDown ^ 2)) * q11EdgeEndpointPi082P08AtanH1)) = q11EdgeEndpointPi082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082P08AtanDown ^ 2) 0 5 q11EdgeEndpointPi082P08AtanH1 q11EdgeEndpointPi082P08AtanH0 q11EdgeEndpointPi082P08AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082P08AtanP0_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082P08AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082P08AtanP1_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082P08AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08AtanP0 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08AtanP0 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = q11EdgeEndpointPi082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08AtanDown ^ 2) 0 q11EdgeEndpointPi082P08AtanP0 q11EdgeEndpointPi082P08AtanP1 q11EdgeEndpointPi082P08AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082P08AtanP2_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082P08AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08AtanP1 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08AtanP1 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = q11EdgeEndpointPi082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08AtanDown ^ 2) 1 q11EdgeEndpointPi082P08AtanP1 q11EdgeEndpointPi082P08AtanP2 q11EdgeEndpointPi082P08AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082P08AtanP3_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082P08AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08AtanP2 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08AtanP2 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = q11EdgeEndpointPi082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08AtanDown ^ 2) 2 q11EdgeEndpointPi082P08AtanP2 q11EdgeEndpointPi082P08AtanP3 q11EdgeEndpointPi082P08AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082P08AtanP4_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082P08AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08AtanP3 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08AtanP3 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = q11EdgeEndpointPi082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08AtanDown ^ 2) 3 q11EdgeEndpointPi082P08AtanP3 q11EdgeEndpointPi082P08AtanP4 q11EdgeEndpointPi082P08AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082P08AtanP5_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082P08AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08AtanP4 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08AtanP4 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = q11EdgeEndpointPi082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08AtanDown ^ 2) 4 q11EdgeEndpointPi082P08AtanP4 q11EdgeEndpointPi082P08AtanP5 q11EdgeEndpointPi082P08AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082P08AtanP6_exact : (q11EdgeEndpointPi082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082P08AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082P08AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082P08AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanDown) := pow_two q11EdgeEndpointPi082P08AtanDown
  have hBridge10 : (q11EdgeEndpointPi082P08AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082P08AtanP5 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082P08AtanP5 * (q11EdgeEndpointPi082P08AtanDown ^ 2)) = q11EdgeEndpointPi082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082P08AtanDown ^ 2) 5 q11EdgeEndpointPi082P08AtanP5 q11EdgeEndpointPi082P08AtanP6 q11EdgeEndpointPi082P08AtanP5_exact hBridge19
def q11EdgeEndpointPi082P08AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P08AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P08AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082P08AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082P08AtanSeries_exact : atser q11EdgeEndpointPi082P08AtanRatio = q11EdgeEndpointPi082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082P08AtanRatio q11EdgeEndpointPi082P08AtanDown q11EdgeEndpointPi082P08AtanUp q11EdgeEndpointPi082P08AtanH0 q11EdgeEndpointPi082P08AtanP6 q11EdgeEndpointPi082P08AtanSeries
    q11EdgeEndpointPi082P08AtanDown_exact q11EdgeEndpointPi082P08AtanUp_exact q11EdgeEndpointPi082P08AtanH0_exact q11EdgeEndpointPi082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P08AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082P08AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082P08AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanH0) - ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanH0) + ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082P08AtanUp - q11EdgeEndpointPi082P08AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanH0) + ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P08AtanUp - q11EdgeEndpointPi082P08AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082P08AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082P08AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanH0) - ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanH0) + ((q11EdgeEndpointPi082P08AtanDown * q11EdgeEndpointPi082P08AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082P08AtanUp - q11EdgeEndpointPi082P08AtanDown)) = q11EdgeEndpointPi082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082P08AtanShifted_exact : atanS q11EdgeEndpointPi082P08AtanReduced = q11EdgeEndpointPi082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082P08AtanReduced q11EdgeEndpointPi082P08AtanRatio q11EdgeEndpointPi082P08AtanIndex q11EdgeEndpointPi082P08AtanSeries q11EdgeEndpointPi082P08AtanShifted
    q11EdgeEndpointPi082P08AtanIndex_exact q11EdgeEndpointPi082P08AtanRatio_exact q11EdgeEndpointPi082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082P08AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082P08AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082P08AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082P08AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082P08AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082P08AtanSeries.lo) = q11EdgeEndpointPi082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082P08AtanSeries.hi) = q11EdgeEndpointPi082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082P08AtanPositive_exact : atanP q11EdgeEndpointPi082P08AtanMagnitude = q11EdgeEndpointPi082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082P08AtanMagnitude q11EdgeEndpointPi082P08AtanReduced q11EdgeEndpointPi082P08AtanShifted q11EdgeEndpointPi082P08AtanPositive
    q11EdgeEndpointPi082P08AtanReduced_exact q11EdgeEndpointPi082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P08AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P08AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082P08AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082P08AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082P08AtanShifted.lo = q11EdgeEndpointPi082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082P08AtanShifted.hi = q11EdgeEndpointPi082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082P08AtanValue_exact : atanI q11EdgeEndpointPi082P08AtanArgument = q11EdgeEndpointPi082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082P08AtanArgument q11EdgeEndpointPi082P08AtanMagnitude q11EdgeEndpointPi082P08AtanPositive q11EdgeEndpointPi082P08AtanValue
    q11EdgeEndpointPi082P08AtanMagnitude_exact q11EdgeEndpointPi082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082P08AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082P08AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082P08AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082P08AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082P08AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082P08AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082P08AtanPositive.lo) = q11EdgeEndpointPi082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082P08AtanPositive.hi) = q11EdgeEndpointPi082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082P08 : EV := ⟨⟨((1021305080927 : Rat) / 1099511627776), ((1021305080929 : Rat) / 1099511627776)⟩, ⟨((740224396919 : Rat) / 2199023255552), ((740224396921 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082P08AtU_exact : edge q11EdgeEndpointPi082P08U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P08 := by
  refine q11Edge082_exact q11EdgeEndpointPi082P08U q11EdgeEndpointPi082Y q11EdgeEndpointPi082P08LogArgument q11EdgeEndpointPi082P08AtanArgument q11EdgeEndpointPi082P08LogValue q11EdgeEndpointPi082P08AtanValue q11EdgeEndpointPi082P08
    q11EdgeEndpointPi082P08LogArgument_exact q11EdgeEndpointPi082P08AtanArgument_exact q11EdgeEndpointPi082P08LogValue_exact q11EdgeEndpointPi082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082P08U = N3.frac (-7001) (5000) := by simp only [q11EdgeEndpointPi082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-7001 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
  have hBridge19 : q11EdgeEndpointPi082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082P08LogValue.lo = N3.frac (740224396919) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082P08LogValue.hi = N3.frac (740224396921) (1099511627776) := by simp only [q11EdgeEndpointPi082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (740224396919 : Int) * (2199023255552 : Int) = (740224396919 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) = N3.frac (740224396919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (740224396921 : Int) * (2199023255552 : Int) = (740224396921 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) = N3.frac (740224396921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082P08AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082P08AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((740224396921 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1458798858631 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1458798858631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-7001 : Int) * (-1458798858631 : Int) * (10995116277760000 : Int) = (10213050809275631 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) - (1 : Rat))) = N3.frac (10213050809275631) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10213050809275631 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (10213050809275631 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.lo)) = N3.frac (10213050809275631) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((740224396919 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1458798858633 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1458798858633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-7001 : Int) * (-1458798858633 : Int) * (10995116277760000 : Int) = (10213050809289633 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) - (1 : Rat))) = N3.frac (10213050809289633) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10213050809289633 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (10213050809289633 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.hi)) = N3.frac (10213050809289633) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (1021305080927 : Int) * 10995116277760000 ≤ (10213050809275631 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10213050809275631 : Int) * 1099511627776 < ((1021305080927 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.lo))) = N3.frac (1021305080927) 1099511627776 := root129_rdn_cert (1021305080927 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((1021305080929 : Int)-1) * 10995116277760000 < (10213050809289633 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10213050809289633 : Int) * 1099511627776 ≤ (1021305080929 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.hi))) = N3.frac (1021305080929) 1099511627776 := root129_rup_cert (1021305080929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082P08.g.lo = N3.frac (1021305080927) (1099511627776) := by simp only [q11EdgeEndpointPi082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1021305080927 : Int) * 1099511627776 = (1021305080927 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.lo))) = q11EdgeEndpointPi082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082P08.g.hi = N3.frac (1021305080929) (1099511627776) := by simp only [q11EdgeEndpointPi082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1021305080929 : Int) * 1099511627776 = (1021305080929 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082P08AtanValue.hi))) = q11EdgeEndpointPi082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082P08.l.lo = N3.frac (740224396919) (2199023255552) := by simp only [q11EdgeEndpointPi082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (740224396919 : Int) * 2199023255552 = (740224396919 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.lo) = q11EdgeEndpointPi082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082P08.l.hi = N3.frac (740224396921) (2199023255552) := by simp only [q11EdgeEndpointPi082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (740224396921 : Int) * 2199023255552 = (740224396921 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082P08LogValue.hi) = q11EdgeEndpointPi082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082P08.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082P08AtanValue.lo = q11EdgeEndpointPi082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082P08.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082P08AtanValue.hi = q11EdgeEndpointPi082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082P08_exact : edge (q11EdgeEndpointPi082X - pinnedEdge 8) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082P08 := by
  rw [q11EdgeEndpointPi082P08U_exact]
  exact q11EdgeEndpointPi082P08AtU_exact

end Li2Lean.P0.Q11Data
end
