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

def q11EdgeEndpoint0082P01U : Rat := ((10157 : Rat) / 5000)
def q11EdgeEndpoint0082P01LogArgument : Rat := ((103164649 : Rat) / 25000000)
def q11EdgeEndpoint0082P01AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P01U_exact : q11EdgeEndpoint0082X - pinnedEdge 1 = q11EdgeEndpoint0082P01U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (12 : Int) * 625) * (5000 : Int) = (10157 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 1) = N3.frac (10157) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P01U = N3.frac (10157) (5000) := by simp only [q11EdgeEndpoint0082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10157 : Int) * 5000 = (10157 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 1) = q11EdgeEndpoint0082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P01LogArgument_exact : q11EdgeEndpoint0082P01U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P01LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P01U = N3.frac (10157) (5000) := by simp only [q11EdgeEndpoint0082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10157 : Int) * (10157 : Int) * (25000000 : Int) = (103164649 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01U * q11EdgeEndpoint0082P01U) = N3.frac (103164649) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01U ^ 2) = (q11EdgeEndpoint0082P01U * q11EdgeEndpoint0082P01U) := pow_two q11EdgeEndpoint0082P01U
  have hBridge8 : (q11EdgeEndpoint0082P01U ^ 2) = N3.frac (103164649) (25000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((103164649 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (103164649 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P01U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (103164649) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P01LogArgument = N3.frac (103164649) (25000000) := by simp only [q11EdgeEndpoint0082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103164649 : Int) * 25000000 = (103164649 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P01U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P01AtanArgument_exact : q11EdgeEndpoint0082P01U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P01AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P01U = N3.frac (10157) (5000) := by simp only [q11EdgeEndpoint0082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P01U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P01U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P01U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P01AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P01LogK : Int := 2
def q11EdgeEndpoint0082P01LogDown : Rat := ((1134307311509 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P01LogUp : Rat := ((567153655755 : Rat) / 549755813888)
def q11EdgeEndpoint0082P01LogY : Rat := ((34795683733 : Rat) / 2233818939285)
theorem q11EdgeEndpoint0082P01LogK_exact : logRed q11EdgeEndpoint0082P01LogArgument = q11EdgeEndpoint0082P01LogK := by
  have hBridge1 : q11EdgeEndpoint0082P01LogArgument = N3.frac (103164649) (25000000) := by simp only [q11EdgeEndpoint0082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1162151 : Int) * 103164649 + (4795716 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P01LogArgument.num = (103164649 : Int) ∧ q11EdgeEndpoint0082P01LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-1162151) (4795716) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 26 ≤ 103164649 := by decide +kernel
  have hInt6 : (103164649 : Nat) < 2 ^ (26 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 103164649 = 26 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (103164649 : Int) * 1 * (100000000 : Int) = (103164649 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P01LogArgument / pow2z (2 : Int)) = N3.frac (103164649) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (103164649 : Int) * 3 ≤ (4 : Int) * 100000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 100000000 ≤ (103164649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (26 : Int) - 24 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 103164649 : Int) - (Nat.log2 25000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P01LogDown_exact : rdn (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK) = q11EdgeEndpoint0082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P01LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogArgument = N3.frac (103164649) (25000000) := by simp only [q11EdgeEndpoint0082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103164649 : Int) * 1 * (100000000 : Int) = (103164649 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK) = N3.frac (103164649) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : (1134307311509 : Int) * 100000000 ≤ (103164649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (103164649 : Int) * 1099511627776 < ((1134307311509 : Int)+1) * 100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK)) = N3.frac (1134307311509) 1099511627776 := root129_rdn_cert (1134307311509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P01LogDown = N3.frac (1134307311509) (1099511627776) := by simp only [q11EdgeEndpoint0082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1134307311509 : Int) * 1099511627776 = (1134307311509 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK)) = q11EdgeEndpoint0082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P01LogUp_exact : rup (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK) = q11EdgeEndpoint0082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P01LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogArgument = N3.frac (103164649) (25000000) := by simp only [q11EdgeEndpoint0082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103164649 : Int) * 1 * (100000000 : Int) = (103164649 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK) = N3.frac (103164649) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : ((1134307311510 : Int)-1) * 100000000 < (103164649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (103164649 : Int) * 1099511627776 ≤ (1134307311510 : Int) * 100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK)) = N3.frac (1134307311510) 1099511627776 := root129_rup_cert (1134307311510 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P01LogUp = N3.frac (567153655755) (549755813888) := by simp only [q11EdgeEndpoint0082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1134307311510 : Int) * 549755813888 = (567153655755 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P01LogArgument / pow2z q11EdgeEndpoint0082P01LogK)) = q11EdgeEndpoint0082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P01LogY_exact : logCoordinate q11EdgeEndpoint0082P01LogDown = q11EdgeEndpoint0082P01LogY := by
  have hBridge1 : q11EdgeEndpoint0082P01LogDown = N3.frac (1134307311509) (1099511627776) := by simp only [q11EdgeEndpoint0082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1134307311509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34795683733 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P01LogDown - (1 : Rat)) = N3.frac (34795683733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1134307311509 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233818939285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P01LogDown + (1 : Rat)) = N3.frac (2233818939285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34795683733 : Int) * 1099511627776 * (2233818939285 : Int) = (34795683733 : Int) * 1099511627776 * (2233818939285 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P01LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P01LogDown + (1 : Rat))) = N3.frac (34795683733) (2233818939285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P01LogDown = ((q11EdgeEndpoint0082P01LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P01LogDown = N3.frac (34795683733) (2233818939285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34795683733 : Int) * 2233818939285 = (34795683733 : Int) * 2233818939285 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P01LogDown = q11EdgeEndpoint0082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P01LogH0 : Rat := ((238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068 : Rat) / 238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125)
def q11EdgeEndpoint0082P01LogH1 : Rat := ((15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287 : Rat) / 47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125)
def q11EdgeEndpoint0082P01LogH2 : Rat := ((1913743854883161550446239512011914663151856499831727730625338082263367101408 : Rat) / 9567060882083046555454294427480003469613949779773660024736928402746302703125)
def q11EdgeEndpoint0082P01LogH3 : Rat := ((273946986442100240482676308050311904589410081699847 : Rat) / 1917267012954892744491819987909020048821941697048125)
def q11EdgeEndpoint0082P01LogH4 : Rat := ((6100034916116667814084564 : Rat) / 54889417588591987679423475)
def q11EdgeEndpoint0082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P01LogP1 : Rat := ((1210739606446960815289 : Rat) / 4989947053508362516311225)
def q11EdgeEndpoint0082P01LogP2 : Rat := ((1465890394619341559000659242671807576153521 : Rat) / 24899571596816788889504155687130130504181061000625)
def q11EdgeEndpoint0082P01LogP3 : Rat := ((1774811559475801685027258767232017643252993423945630700787982569 : Rat) / 124247543923156448772133693863376668436544802334722857464115953282419515625)
def q11EdgeEndpoint0082P01LogP4 : Rat := ((2148834649037248920271685213705202314767973500081314170950040618359432917773760697441 : Rat) / 619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625)
def q11EdgeEndpoint0082P01LogP5 : Rat := ((2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449 : Rat) / 3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625)
def q11EdgeEndpoint0082P01LogP6 : Rat := ((3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761 : Rat) / 15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625)
theorem q11EdgeEndpoint0082P01LogH6_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 6 0 = q11EdgeEndpoint0082P01LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P01LogH5_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 5 1 = q11EdgeEndpoint0082P01LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1210739606446960815289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989947053508362516311225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH6)) = q11EdgeEndpoint0082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 5 0 q11EdgeEndpoint0082P01LogH6 q11EdgeEndpoint0082P01LogH5 q11EdgeEndpoint0082P01LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P01LogH4_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 4 2 = q11EdgeEndpoint0082P01LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH4 = N3.frac (6100034916116667814084564) (54889417588591987679423475) := by simp only [q11EdgeEndpoint0082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54889417588591987679423475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1210739606446960815289 : Int) * (1 : Int) * (54889417588591987679423475 : Int) = (1210739606446960815289 : Int) * 4989947053508362516311225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH5) = N3.frac (1210739606446960815289) (54889417588591987679423475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54889417588591987679423475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54889417588591987679423475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54889417588591987679423475 + (1210739606446960815289 : Int) * 9) * (54889417588591987679423475 : Int) = (6100034916116667814084564 : Int) * 9 * 54889417588591987679423475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH5)) = N3.frac (6100034916116667814084564) (54889417588591987679423475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54889417588591987679423475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54889417588591987679423475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6100034916116667814084564 : Int) * 54889417588591987679423475 = (6100034916116667814084564 : Int) * 54889417588591987679423475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH5)) = q11EdgeEndpoint0082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 4 1 q11EdgeEndpoint0082P01LogH5 q11EdgeEndpoint0082P01LogH4 q11EdgeEndpoint0082P01LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P01LogH3_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 3 3 = q11EdgeEndpoint0082P01LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH3 = N3.frac (273946986442100240482676308050311904589410081699847) (1917267012954892744491819987909020048821941697048125) := by simp only [q11EdgeEndpoint0082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P01LogH4 = N3.frac (6100034916116667814084564) (54889417588591987679423475) := by simp only [q11EdgeEndpoint0082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54889417588591987679423475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (273895287564984677784545712558431435545991671006875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1210739606446960815289 : Int) * (6100034916116667814084564 : Int) * (273895287564984677784545712558431435545991671006875 : Int) = (7385553873651814018656498840067006202630098996 : Int) * 4989947053508362516311225 * 54889417588591987679423475 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH4) = N3.frac (7385553873651814018656498840067006202630098996) (273895287564984677784545712558431435545991671006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (273895287564984677784545712558431435545991671006875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1917267012954892744491819987909020048821941697048125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 273895287564984677784545712558431435545991671006875 + (7385553873651814018656498840067006202630098996 : Int) * 7) * (1917267012954892744491819987909020048821941697048125 : Int) = (273946986442100240482676308050311904589410081699847 : Int) * 7 * 273895287564984677784545712558431435545991671006875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH4)) = N3.frac (273946986442100240482676308050311904589410081699847) (1917267012954892744491819987909020048821941697048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1917267012954892744491819987909020048821941697048125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1917267012954892744491819987909020048821941697048125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (273946986442100240482676308050311904589410081699847 : Int) * 1917267012954892744491819987909020048821941697048125 = (273946986442100240482676308050311904589410081699847 : Int) * 1917267012954892744491819987909020048821941697048125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH4)) = q11EdgeEndpoint0082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 3 2 q11EdgeEndpoint0082P01LogH4 q11EdgeEndpoint0082P01LogH3 q11EdgeEndpoint0082P01LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P01LogH2_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 2 4 = q11EdgeEndpoint0082P01LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH2 = N3.frac (1913743854883161550446239512011914663151856499831727730625338082263367101408) (9567060882083046555454294427480003469613949779773660024736928402746302703125) := by simp only [q11EdgeEndpoint0082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P01LogH3 = N3.frac (273946986442100240482676308050311904589410081699847) (1917267012954892744491819987909020048821941697048125) := by simp only [q11EdgeEndpoint0082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1917267012954892744491819987909020048821941697048125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1210739606446960815289 : Int) * (273946986442100240482676308050311904589410081699847 : Int) * (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) = (331678466552239355380626515913969229066543876995725677952401714106560783 : Int) * 4989947053508362516311225 * 1917267012954892744491819987909020048821941697048125 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH3) = N3.frac (331678466552239355380626515913969229066543876995725677952401714106560783) (9567060882083046555454294427480003469613949779773660024736928402746302703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9567060882083046555454294427480003469613949779773660024736928402746302703125 + (331678466552239355380626515913969229066543876995725677952401714106560783 : Int) * 5) * (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) = (1913743854883161550446239512011914663151856499831727730625338082263367101408 : Int) * 5 * 9567060882083046555454294427480003469613949779773660024736928402746302703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH3)) = N3.frac (1913743854883161550446239512011914663151856499831727730625338082263367101408) (9567060882083046555454294427480003469613949779773660024736928402746302703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1913743854883161550446239512011914663151856499831727730625338082263367101408 : Int) * 9567060882083046555454294427480003469613949779773660024736928402746302703125 = (1913743854883161550446239512011914663151856499831727730625338082263367101408 : Int) * 9567060882083046555454294427480003469613949779773660024736928402746302703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH3)) = q11EdgeEndpoint0082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 2 3 q11EdgeEndpoint0082P01LogH3 q11EdgeEndpoint0082P01LogH2 q11EdgeEndpoint0082P01LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P01LogH1_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 1 5 = q11EdgeEndpoint0082P01LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH1 = N3.frac (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287) (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125) := by simp only [q11EdgeEndpoint0082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P01LogH2 = N3.frac (1913743854883161550446239512011914663151856499831727730625338082263367101408) (9567060882083046555454294427480003469613949779773660024736928402746302703125) := by simp only [q11EdgeEndpoint0082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9567060882083046555454294427480003469613949779773660024736928402746302703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1210739606446960815289 : Int) * (1913743854883161550446239512011914663151856499831727730625338082263367101408 : Int) * (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) = (2317045481701528705254520741380286340623112343299052686455318881126115555641778275311620419826912 : Int) * 4989947053508362516311225 * 9567060882083046555454294427480003469613949779773660024736928402746302703125 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH2) = N3.frac (2317045481701528705254520741380286340623112343299052686455318881126115555641778275311620419826912) (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 + (2317045481701528705254520741380286340623112343299052686455318881126115555641778275311620419826912 : Int) * 3) * (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) = (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287 : Int) * 3 * 47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH2)) = N3.frac (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287) (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287 : Int) * 47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 = (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287 : Int) * 47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH2)) = q11EdgeEndpoint0082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 1 4 q11EdgeEndpoint0082P01LogH2 q11EdgeEndpoint0082P01LogH1 q11EdgeEndpoint0082P01LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P01LogH0_exact : hsum (q11EdgeEndpoint0082P01LogY ^ 2) 0 6 = q11EdgeEndpoint0082P01LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge8 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P01LogH0 = N3.frac (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068) (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125) := by simp only [q11EdgeEndpoint0082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P01LogH1 = N3.frac (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287) (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125) := by simp only [q11EdgeEndpoint0082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1210739606446960815289 : Int) * (15915359465243506130161715502574827063677183324998537381364431393704411042967391756484626327513186287 : Int) * (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) = (19269356055410835348293320702721487819040364933207834876937905530734898877580419067734124654150768460866790596735654741943 : Int) * 4989947053508362516311225 * 47739127259285413804369382945500340332009680637965714986033928224469854782235249934627944121280078125 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH1) = N3.frac (19269356055410835348293320702721487819040364933207834876937905530734898877580419067734124654150768460866790596735654741943) (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 + (19269356055410835348293320702721487819040364933207834876937905530734898877580419067734124654150768460866790596735654741943 : Int) * 1) * (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) = (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068 : Int) * 1 * 238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH1)) = N3.frac (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068) (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068 : Int) * 238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 = (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068 : Int) * 238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P01LogY ^ 2) * q11EdgeEndpoint0082P01LogH1)) = q11EdgeEndpoint0082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 0 5 q11EdgeEndpoint0082P01LogH1 q11EdgeEndpoint0082P01LogH0 q11EdgeEndpoint0082P01LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P01LogP0_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P01LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P01LogP1_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P01LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP1 = N3.frac (1210739606446960815289) (4989947053508362516311225) := by simp only [q11EdgeEndpoint0082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge10 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1210739606446960815289 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 1 * 4989947053508362516311225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogP0 * (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1210739606446960815289 : Int) * 4989947053508362516311225 = (1210739606446960815289 : Int) * 4989947053508362516311225 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01LogP0 * (q11EdgeEndpoint0082P01LogY ^ 2)) = q11EdgeEndpoint0082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 0 q11EdgeEndpoint0082P01LogP0 q11EdgeEndpoint0082P01LogP1 q11EdgeEndpoint0082P01LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P01LogP2_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P01LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP2 = N3.frac (1465890394619341559000659242671807576153521) (24899571596816788889504155687130130504181061000625) := by simp only [q11EdgeEndpoint0082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01LogP1 = N3.frac (1210739606446960815289) (4989947053508362516311225) := by simp only [q11EdgeEndpoint0082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge10 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge9.trans hBridge8
  have hInt11 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24899571596816788889504155687130130504181061000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1210739606446960815289 : Int) * (1210739606446960815289 : Int) * (24899571596816788889504155687130130504181061000625 : Int) = (1465890394619341559000659242671807576153521 : Int) * 4989947053508362516311225 * 4989947053508362516311225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogP1 * (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (1465890394619341559000659242671807576153521) (24899571596816788889504155687130130504181061000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24899571596816788889504155687130130504181061000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24899571596816788889504155687130130504181061000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1465890394619341559000659242671807576153521 : Int) * 24899571596816788889504155687130130504181061000625 = (1465890394619341559000659242671807576153521 : Int) * 24899571596816788889504155687130130504181061000625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01LogP1 * (q11EdgeEndpoint0082P01LogY ^ 2)) = q11EdgeEndpoint0082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 1 q11EdgeEndpoint0082P01LogP1 q11EdgeEndpoint0082P01LogP2 q11EdgeEndpoint0082P01LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P01LogP3_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P01LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP3 = N3.frac (1774811559475801685027258767232017643252993423945630700787982569) (124247543923156448772133693863376668436544802334722857464115953282419515625) := by simp only [q11EdgeEndpoint0082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01LogP2 = N3.frac (1465890394619341559000659242671807576153521) (24899571596816788889504155687130130504181061000625) := by simp only [q11EdgeEndpoint0082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge10 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge9.trans hBridge8
  have hInt11 : (24899571596816788889504155687130130504181061000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (124247543923156448772133693863376668436544802334722857464115953282419515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1465890394619341559000659242671807576153521 : Int) * (1210739606446960815289 : Int) * (124247543923156448772133693863376668436544802334722857464115953282419515625 : Int) = (1774811559475801685027258767232017643252993423945630700787982569 : Int) * 24899571596816788889504155687130130504181061000625 * 4989947053508362516311225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogP2 * (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (1774811559475801685027258767232017643252993423945630700787982569) (124247543923156448772133693863376668436544802334722857464115953282419515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124247543923156448772133693863376668436544802334722857464115953282419515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (124247543923156448772133693863376668436544802334722857464115953282419515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1774811559475801685027258767232017643252993423945630700787982569 : Int) * 124247543923156448772133693863376668436544802334722857464115953282419515625 = (1774811559475801685027258767232017643252993423945630700787982569 : Int) * 124247543923156448772133693863376668436544802334722857464115953282419515625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01LogP2 * (q11EdgeEndpoint0082P01LogY ^ 2)) = q11EdgeEndpoint0082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 2 q11EdgeEndpoint0082P01LogP2 q11EdgeEndpoint0082P01LogP3 q11EdgeEndpoint0082P01LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P01LogP4_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P01LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP4 = N3.frac (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441) (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625) := by simp only [q11EdgeEndpoint0082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01LogP3 = N3.frac (1774811559475801685027258767232017643252993423945630700787982569) (124247543923156448772133693863376668436544802334722857464115953282419515625) := by simp only [q11EdgeEndpoint0082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge10 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge9.trans hBridge8
  have hInt11 : (124247543923156448772133693863376668436544802334722857464115953282419515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1774811559475801685027258767232017643252993423945630700787982569 : Int) * (1210739606446960815289 : Int) * (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 : Int) = (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441 : Int) * 124247543923156448772133693863376668436544802334722857464115953282419515625 * 4989947053508362516311225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogP3 * (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441) (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441 : Int) * 619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 = (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441 : Int) * 619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01LogP3 * (q11EdgeEndpoint0082P01LogY ^ 2)) = q11EdgeEndpoint0082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 3 q11EdgeEndpoint0082P01LogP3 q11EdgeEndpoint0082P01LogP4 q11EdgeEndpoint0082P01LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P01LogP5_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P01LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP5 = N3.frac (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449) (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625) := by simp only [q11EdgeEndpoint0082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01LogP4 = N3.frac (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441) (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625) := by simp only [q11EdgeEndpoint0082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge10 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge9.trans hBridge8
  have hInt11 : (619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2148834649037248920271685213705202314767973500081314170950040618359432917773760697441 : Int) * (1210739606446960815289 : Int) * (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 : Int) = (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449 : Int) * 619988665705005374082719259032471952363762086207346947870570496421686425743314934215947326250390625 * 4989947053508362516311225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogP4 * (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449) (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449 : Int) * 3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 = (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449 : Int) * 3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01LogP4 * (q11EdgeEndpoint0082P01LogY ^ 2)) = q11EdgeEndpoint0082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 4 q11EdgeEndpoint0082P01LogP4 q11EdgeEndpoint0082P01LogP5 q11EdgeEndpoint0082P01LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P01LogP6_exact : (q11EdgeEndpoint0082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P01LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P01LogP6 = N3.frac (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761) (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625) := by simp only [q11EdgeEndpoint0082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01LogP5 = N3.frac (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449) (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625) := by simp only [q11EdgeEndpoint0082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge10 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge9.trans hBridge8
  have hInt11 : (3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2601679217294951923708606524931729833232107640016274727760959913598875451718431262529865728425814615975449 : Int) * (1210739606446960815289 : Int) * (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 : Int) = (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761 : Int) * 3093710615643272731935462963081679702195008474858938174219485521432426839195273501544513334216722899815057755720090322265625 * 4989947053508362516311225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01LogP5 * (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761) (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761 : Int) * 15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 = (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761 : Int) * 15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01LogP5 * (q11EdgeEndpoint0082P01LogY ^ 2)) = q11EdgeEndpoint0082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01LogY ^ 2) 5 q11EdgeEndpoint0082P01LogP5 q11EdgeEndpoint0082P01LogP6 q11EdgeEndpoint0082P01LogP5_exact hBridge19
def q11EdgeEndpoint0082P01LogPositive : QI := ⟨((194812902467 : Rat) / 137438953472), ((779251609869 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P01LogPositive_exact : logPos q11EdgeEndpoint0082P01LogArgument q11EdgeEndpoint0082P01LogK = q11EdgeEndpoint0082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P01LogArgument q11EdgeEndpoint0082P01LogK q11EdgeEndpoint0082P01LogDown q11EdgeEndpoint0082P01LogUp q11EdgeEndpoint0082P01LogY q11EdgeEndpoint0082P01LogH0 q11EdgeEndpoint0082P01LogP6 q11EdgeEndpoint0082P01LogPositive
    q11EdgeEndpoint0082P01LogDown_exact q11EdgeEndpoint0082P01LogUp_exact q11EdgeEndpoint0082P01LogY_exact q11EdgeEndpoint0082P01LogH0_exact q11EdgeEndpoint0082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01LogDown = N3.frac (1134307311509) (1099511627776) := by simp only [q11EdgeEndpoint0082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P01LogUp = N3.frac (567153655755) (549755813888) := by simp only [q11EdgeEndpoint0082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P01LogY = N3.frac (34795683733) (2233818939285) := by simp only [q11EdgeEndpoint0082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P01LogH0 = N3.frac (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068) (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125) := by simp only [q11EdgeEndpoint0082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P01LogP6 = N3.frac (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761) (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625) := by simp only [q11EdgeEndpoint0082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1134307311509 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2233818939285 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2233818939285 ≤ (34795683733 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpoint0082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34795683733 : Int) * (238234986760587411194378941477992058556834692929071447249777323055827601516913640037995260859341814054220313981043690469195068 : Int) * (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) = (8289549253456841749220833435023527249429236380722141479863844387725946324954478069035889200214491560373144559188354410821257965211428844 : Int) * 2233818939285 * 238215717404532000359030648157289337069015652564138239414900385150296866618036059618927526734687663285759447190446954814453125 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0) = N3.frac (8289549253456841749220833435023527249429236380722141479863844387725946324954478069035889200214491560373144559188354410821257965211428844) (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (8289549253456841749220833435023527249429236380722141479863844387725946324954478069035889200214491560373144559188354410821257965211428844 : Int) * (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) = (16579098506913683498441666870047054498858472761444282959727688775451892649908956138071778400428983120746289118376708821642515930422857688 : Int) * 1 * 532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) = N3.frac (16579098506913683498441666870047054498858472761444282959727688775451892649908956138071778400428983120746289118376708821642515930422857688) (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (34484473033744719552743848047560835320595836734358115194973910760235386712345793921460444074215565358460695307911119698350740749849771454752245667575020751953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34795683733 : Int) * (3149956071648927141982499423809729456035478781949401134230541741521141670944045859747130388435628171064058391243453129047839761 : Int) * (34484473033744719552743848047560835320595836734358115194973910760235386712345793921460444074215565358460695307911119698350740749849771454752245667575020751953125 : Int) = (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * 2233818939285 * 15437452170936690981303785569654558485791532438031464129391976420770543674052979713928078955975788177345914998246656876361295609951314055859619140625 := by decide +kernel
  have hBridge31 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) = N3.frac (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813) (34484473033744719552743848047560835320595836734358115194973910760235386712345793921460444074215565358460695307911119698350740749849771454752245667575020751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2233818939285 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (34795683733 : Int) * (34795683733 : Int) * (4989947053508362516311225 : Int) = (1210739606446960815289 : Int) * 2233818939285 * 2233818939285 := by decide +kernel
  have hBridge36 : (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) = N3.frac (1210739606446960815289) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpoint0082P01LogY ^ 2) = (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogY) := pow_two q11EdgeEndpoint0082P01LogY
  have hBridge38 : (q11EdgeEndpoint0082P01LogY ^ 2) = N3.frac (1210739606446960815289) (4989947053508362516311225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4989947053508362516311225 - (1210739606446960815289 : Int) * 1) * (4989947053508362516311225 : Int) = (4988736313901915555495936 : Int) * 1 * 4989947053508362516311225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2)) = N3.frac (4988736313901915555495936) (4989947053508362516311225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34484473033744719552743848047560835320595836734358115194973910760235386712345793921460444074215565358460695307911119698350740749849771454752245667575020751953125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4989947053508362516311225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (34476105867347622841731146877844367263655259136760354593463827209010567142251649515999618754944209286709745186244183307115311255167113264417973311897600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4988736313901915555495936 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * 4989947053508362516311225 * (34476105867347622841731146877844367263655259136760354593463827209010567142251649515999618754944209286709745186244183307115311255167113264417973311897600000000000 : Int) = (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * 34484473033744719552743848047560835320595836734358115194973910760235386712345793921460444074215565358460695307911119698350740749849771454752245667575020751953125 * (4988736313901915555495936 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))) = N3.frac (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813) (34476105867347622841731146877844367263655259136760354593463827209010567142251649515999618754944209286709745186244183307115311255167113264417973311897600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (34476105867347622841731146877844367263655259136760354593463827209010567142251649515999618754944209286709745186244183307115311255167113264417973311897600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * (17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 : Int) = (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * 1 * 34476105867347622841731146877844367263655259136760354593463827209010567142251649515999618754944209286709745186244183307115311255167113264417973311897600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2)))) = N3.frac (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813) (17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeEndpoint0082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeEndpoint0082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeEndpoint0082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpoint0082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((567153655755 : Int) * 1099511627776 - (1134307311509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeEndpoint0082P01LogUp - q11EdgeEndpoint0082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1134307311509 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1134307311509 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1134307311509 : Int) = (1 : Int) * 1099511627776 * (1134307311509 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpoint0082P01LogUp - q11EdgeEndpoint0082P01LogDown) / q11EdgeEndpoint0082P01LogDown) = N3.frac (1) (1134307311509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (442443358630961159802216384932336046550242492255091217282785782515635611658896168788661774021784019179441729890133685774646494441311286893363990836019200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((16579098506913683498441666870047054498858472761444282959727688775451892649908956138071778400428983120746289118376708821642515930422857688 : Int) * 17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 - (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * 532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625) * (442443358630961159802216384932336046550242492255091217282785782515635611658896168788661774021784019179441729890133685774646494441311286893363990836019200000000000 : Int) = (13784791795532886877455473543796939386121551087003879235125726414088224257247910577392236135661181023048229667753560539552128925411105903811847648199188661825461 : Int) * 532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 * 17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) = N3.frac (13784791795532886877455473543796939386121551087003879235125726414088224257247910577392236135661181023048229667753560539552128925411105903811847648199188661825461) (442443358630961159802216384932336046550242492255091217282785782515635611658896168788661774021784019179441729890133685774646494441311286893363990836019200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpoint0082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (442443358630961159802216384932336046550242492255091217282785782515635611658896168788661774021784019179441729890133685774646494441311286893363990836019200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4320735924130480076193519384104844204592211838428625168777204907379254020106407898326775136931484562299235643458336775143032172278430536068007723008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((13784791795532886877455473543796939386121551087003879235125726414088224257247910577392236135661181023048229667753560539552128925411105903811847648199188661825461 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 442443358630961159802216384932336046550242492255091217282785782515635611658896168788661774021784019179441729890133685774646494441311286893363990836019200000000000) * (4320735924130480076193519384104844204592211838428625168777204907379254020106407898326775136931484562299235643458336775143032172278430536068007723008000000000000000000000 : Int) = (6124428954888474910024875505451229049903011163290787212540065794078494242890800933752455285114658537320469707018027661643184407776664641170831130319361362684559647510797 : Int) * 442443358630961159802216384932336046550242492255091217282785782515635611658896168788661774021784019179441729890133685774646494441311286893363990836019200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogK : Rat) * L2.lo)) = N3.frac (6124428954888474910024875505451229049903011163290787212540065794078494242890800933752455285114658537320469707018027661643184407776664641170831130319361362684559647510797) (4320735924130480076193519384104844204592211838428625168777204907379254020106407898326775136931484562299235643458336775143032172278430536068007723008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((16579098506913683498441666870047054498858472761444282959727688775451892649908956138071778400428983120746289118376708821642515930422857688 : Int) * 17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 + (109604875241939156641182636571738076120504647723943431075437410747224679915256175275209224350319558469530197865151971685157867750618307813 : Int) * 532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625) * (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 : Int) = (8270875077319732126476659956435615357697479077408737073819947391602832012025869818686356201538098504027414244762126166132138885340910223015011451246232240975917 : Int) * 532130781173606986293849081637522106772349375849885372399900157380374111891560435947833709079768475616770406168632189988680003674853515625 * 17238052933673811420865573438922183631827629568380177296731913604505283571125824757999809377472104643354872593122091653557655627583556632208986655948800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) = N3.frac (8270875077319732126476659956435615357697479077408737073819947391602832012025869818686356201538098504027414244762126166132138885340910223015011451246232240975917) (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1134307311509 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8270875077319732126476659956435615357697479077408737073819947391602832012025869818686356201538098504027414244762126166132138885340910223015011451246232240975917 : Int) * 1134307311509 + (1 : Int) * 265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000) * (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 : Int) = (8270875077553765719035822785695309647780580934695317368103341427295002478290339306591052190868371634783918191823968324072353865647264319756659391567512240975917 : Int) * 265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 * 1134307311509 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogUp - q11EdgeEndpoint0082P01LogDown) / q11EdgeEndpoint0082P01LogDown)) = N3.frac (8270875077553765719035822785695309647780580934695317368103341427295002478290339306591052190868371634783918191823968324072353865647264319756659391567512240975917) (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpoint0082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (12962207772391440228580558152314532613776635515285875506331614722137762060319223694980325410794453686897706930375010325429096516835291608204023169024000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((8270875077553765719035822785695309647780580934695317368103341427295002478290339306591052190868371634783918191823968324072353865647264319756659391567512240975917 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000) * (12962207772391440228580558152314532613776635515285875506331614722137762060319223694980325410794453686897706930375010325429096516835291608204023169024000000000000000000000 : Int) = (18373286864676852151612393639877822862983950967626843721745597605357952327533776624459244431684910105296437173788359001695002763675148279000731994277301499584571383401689 : Int) * 265466015178576695881329830959401627930145495353054730369671469509381366995337701273197064413070411507665037934080211464787896664786772136018394501611520000000000 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogUp - q11EdgeEndpoint0082P01LogDown) / q11EdgeEndpoint0082P01LogDown)) + ((q11EdgeEndpoint0082P01LogK : Rat) * L2.hi)) = N3.frac (18373286864676852151612393639877822862983950967626843721745597605357952327533776624459244431684910105296437173788359001695002763675148279000731994277301499584571383401689) (12962207772391440228580558152314532613776635515285875506331614722137762060319223694980325410794453686897706930375010325429096516835291608204023169024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4320735924130480076193519384104844204592211838428625168777204907379254020106407898326775136931484562299235643458336775143032172278430536068007723008000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1558503219736 : Int) * 4320735924130480076193519384104844204592211838428625168777204907379254020106407898326775136931484562299235643458336775143032172278430536068007723008000000000000000000000 ≤ (6124428954888474910024875505451229049903011163290787212540065794078494242890800933752455285114658537320469707018027661643184407776664641170831130319361362684559647510797 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6124428954888474910024875505451229049903011163290787212540065794078494242890800933752455285114658537320469707018027661643184407776664641170831130319361362684559647510797 : Int) * 1099511627776 < ((1558503219736 : Int)+1) * 4320735924130480076193519384104844204592211838428625168777204907379254020106407898326775136931484562299235643458336775143032172278430536068007723008000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogK : Rat) * L2.lo))) = N3.frac (1558503219736) 1099511627776 := root129_rdn_cert (1558503219736 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12962207772391440228580558152314532613776635515285875506331614722137762060319223694980325410794453686897706930375010325429096516835291608204023169024000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1558503219738 : Int)-1) * 12962207772391440228580558152314532613776635515285875506331614722137762060319223694980325410794453686897706930375010325429096516835291608204023169024000000000000000000000 < (18373286864676852151612393639877822862983950967626843721745597605357952327533776624459244431684910105296437173788359001695002763675148279000731994277301499584571383401689 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (18373286864676852151612393639877822862983950967626843721745597605357952327533776624459244431684910105296437173788359001695002763675148279000731994277301499584571383401689 : Int) * 1099511627776 ≤ (1558503219738 : Int) * 12962207772391440228580558152314532613776635515285875506331614722137762060319223694980325410794453686897706930375010325429096516835291608204023169024000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogUp - q11EdgeEndpoint0082P01LogDown) / q11EdgeEndpoint0082P01LogDown)) + ((q11EdgeEndpoint0082P01LogK : Rat) * L2.hi))) = N3.frac (1558503219738) 1099511627776 := root129_rup_cert (1558503219738 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpoint0082P01LogPositive.lo = N3.frac (194812902467) (137438953472) := by simp only [q11EdgeEndpoint0082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpoint0082P01LogPositive.hi = N3.frac (779251609869) (549755813888) := by simp only [q11EdgeEndpoint0082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1558503219736 : Int) * 137438953472 = (194812902467 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1558503219738 : Int) * 549755813888 = (779251609869 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P01LogY * q11EdgeEndpoint0082P01LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P01LogY ^ 2))))) + ((q11EdgeEndpoint0082P01LogUp - q11EdgeEndpoint0082P01LogDown) / q11EdgeEndpoint0082P01LogDown)) + ((q11EdgeEndpoint0082P01LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpoint0082P01LogValue : QI := ⟨((194812902467 : Rat) / 137438953472), ((779251609869 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P01LogValue_exact : logI q11EdgeEndpoint0082P01LogArgument = q11EdgeEndpoint0082P01LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P01LogArgument q11EdgeEndpoint0082P01LogK q11EdgeEndpoint0082P01LogPositive q11EdgeEndpoint0082P01LogValue q11EdgeEndpoint0082P01LogK_exact q11EdgeEndpoint0082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01LogArgument = N3.frac (103164649) (25000000) := by simp only [q11EdgeEndpoint0082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (103164649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P01LogPositive.lo = N3.frac (194812902467) (137438953472) := by simp only [q11EdgeEndpoint0082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P01LogPositive.hi = N3.frac (779251609869) (549755813888) := by simp only [q11EdgeEndpoint0082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P01LogValue.lo = N3.frac (194812902467) (137438953472) := by simp only [q11EdgeEndpoint0082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P01LogValue.hi = N3.frac (779251609869) (549755813888) := by simp only [q11EdgeEndpoint0082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (194812902467 : Int) * 137438953472 = (194812902467 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P01LogPositive.lo = q11EdgeEndpoint0082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (779251609869 : Int) * 549755813888 = (779251609869 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P01LogPositive.hi = q11EdgeEndpoint0082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P01AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P01AtanArgument = q11EdgeEndpoint0082P01AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P01AtanArgument = q11EdgeEndpoint0082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P01AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P01AtanMagnitude = q11EdgeEndpoint0082P01AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P01AtanMagnitude = q11EdgeEndpoint0082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P01AtanIndex_exact : atIdx q11EdgeEndpoint0082P01AtanReduced = q11EdgeEndpoint0082P01AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P01AtanIndex]
theorem q11EdgeEndpoint0082P01AtanRatio_exact : (q11EdgeEndpoint0082P01AtanReduced - (q11EdgeEndpoint0082P01AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P01AtanReduced * ((q11EdgeEndpoint0082P01AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P01AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P01AtanReduced - ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P01AtanReduced * ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P01AtanReduced * ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P01AtanReduced - ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P01AtanReduced * ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P01AtanReduced - ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P01AtanReduced * ((q11EdgeEndpoint0082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P01AtanDown_exact : rdn q11EdgeEndpoint0082P01AtanRatio = q11EdgeEndpoint0082P01AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P01AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P01AtanRatio) = q11EdgeEndpoint0082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P01AtanUp_exact : rup q11EdgeEndpoint0082P01AtanRatio = q11EdgeEndpoint0082P01AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P01AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P01AtanRatio) = q11EdgeEndpoint0082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P01AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P01AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P01AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P01AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P01AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P01AtanH6_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P01AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P01AtanH5_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P01AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH6)) = q11EdgeEndpoint0082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P01AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P01AtanH6 q11EdgeEndpoint0082P01AtanH5 q11EdgeEndpoint0082P01AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P01AtanH4_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P01AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH5)) = q11EdgeEndpoint0082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P01AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P01AtanH5 q11EdgeEndpoint0082P01AtanH4 q11EdgeEndpoint0082P01AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P01AtanH3_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P01AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P01AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH4)) = q11EdgeEndpoint0082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P01AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P01AtanH4 q11EdgeEndpoint0082P01AtanH3 q11EdgeEndpoint0082P01AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P01AtanH2_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P01AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P01AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH3)) = q11EdgeEndpoint0082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P01AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P01AtanH3 q11EdgeEndpoint0082P01AtanH2 q11EdgeEndpoint0082P01AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P01AtanH1_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P01AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P01AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH2)) = q11EdgeEndpoint0082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P01AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P01AtanH2 q11EdgeEndpoint0082P01AtanH1 q11EdgeEndpoint0082P01AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P01AtanH0_exact : hsum (-q11EdgeEndpoint0082P01AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P01AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P01AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P01AtanDown ^ 2)) * q11EdgeEndpoint0082P01AtanH1)) = q11EdgeEndpoint0082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P01AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P01AtanH1 q11EdgeEndpoint0082P01AtanH0 q11EdgeEndpoint0082P01AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P01AtanP0_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P01AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P01AtanP1_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P01AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01AtanP0 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01AtanP0 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = q11EdgeEndpoint0082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01AtanDown ^ 2) 0 q11EdgeEndpoint0082P01AtanP0 q11EdgeEndpoint0082P01AtanP1 q11EdgeEndpoint0082P01AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P01AtanP2_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P01AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01AtanP1 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01AtanP1 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = q11EdgeEndpoint0082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01AtanDown ^ 2) 1 q11EdgeEndpoint0082P01AtanP1 q11EdgeEndpoint0082P01AtanP2 q11EdgeEndpoint0082P01AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P01AtanP3_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P01AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01AtanP2 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01AtanP2 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = q11EdgeEndpoint0082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01AtanDown ^ 2) 2 q11EdgeEndpoint0082P01AtanP2 q11EdgeEndpoint0082P01AtanP3 q11EdgeEndpoint0082P01AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P01AtanP4_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P01AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01AtanP3 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01AtanP3 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = q11EdgeEndpoint0082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01AtanDown ^ 2) 3 q11EdgeEndpoint0082P01AtanP3 q11EdgeEndpoint0082P01AtanP4 q11EdgeEndpoint0082P01AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P01AtanP5_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P01AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01AtanP4 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01AtanP4 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = q11EdgeEndpoint0082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01AtanDown ^ 2) 4 q11EdgeEndpoint0082P01AtanP4 q11EdgeEndpoint0082P01AtanP5 q11EdgeEndpoint0082P01AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P01AtanP6_exact : (q11EdgeEndpoint0082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P01AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P01AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanDown) := pow_two q11EdgeEndpoint0082P01AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P01AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P01AtanP5 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P01AtanP5 * (q11EdgeEndpoint0082P01AtanDown ^ 2)) = q11EdgeEndpoint0082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P01AtanDown ^ 2) 5 q11EdgeEndpoint0082P01AtanP5 q11EdgeEndpoint0082P01AtanP6 q11EdgeEndpoint0082P01AtanP5_exact hBridge19
def q11EdgeEndpoint0082P01AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P01AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P01AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P01AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P01AtanSeries_exact : atser q11EdgeEndpoint0082P01AtanRatio = q11EdgeEndpoint0082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P01AtanRatio q11EdgeEndpoint0082P01AtanDown q11EdgeEndpoint0082P01AtanUp q11EdgeEndpoint0082P01AtanH0 q11EdgeEndpoint0082P01AtanP6 q11EdgeEndpoint0082P01AtanSeries
    q11EdgeEndpoint0082P01AtanDown_exact q11EdgeEndpoint0082P01AtanUp_exact q11EdgeEndpoint0082P01AtanH0_exact q11EdgeEndpoint0082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P01AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P01AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P01AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanH0) - ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanH0) + ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P01AtanUp - q11EdgeEndpoint0082P01AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanH0) + ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P01AtanUp - q11EdgeEndpoint0082P01AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanH0) - ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanH0) + ((q11EdgeEndpoint0082P01AtanDown * q11EdgeEndpoint0082P01AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P01AtanUp - q11EdgeEndpoint0082P01AtanDown)) = q11EdgeEndpoint0082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P01AtanShifted_exact : atanS q11EdgeEndpoint0082P01AtanReduced = q11EdgeEndpoint0082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P01AtanReduced q11EdgeEndpoint0082P01AtanRatio q11EdgeEndpoint0082P01AtanIndex q11EdgeEndpoint0082P01AtanSeries q11EdgeEndpoint0082P01AtanShifted
    q11EdgeEndpoint0082P01AtanIndex_exact q11EdgeEndpoint0082P01AtanRatio_exact q11EdgeEndpoint0082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P01AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P01AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P01AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P01AtanSeries.lo) = q11EdgeEndpoint0082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P01AtanSeries.hi) = q11EdgeEndpoint0082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P01AtanPositive_exact : atanP q11EdgeEndpoint0082P01AtanMagnitude = q11EdgeEndpoint0082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P01AtanMagnitude q11EdgeEndpoint0082P01AtanReduced q11EdgeEndpoint0082P01AtanShifted q11EdgeEndpoint0082P01AtanPositive
    q11EdgeEndpoint0082P01AtanReduced_exact q11EdgeEndpoint0082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P01AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P01AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P01AtanShifted.lo = q11EdgeEndpoint0082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P01AtanShifted.hi = q11EdgeEndpoint0082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P01AtanValue_exact : atanI q11EdgeEndpoint0082P01AtanArgument = q11EdgeEndpoint0082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P01AtanArgument q11EdgeEndpoint0082P01AtanMagnitude q11EdgeEndpoint0082P01AtanPositive q11EdgeEndpoint0082P01AtanValue
    q11EdgeEndpoint0082P01AtanMagnitude_exact q11EdgeEndpoint0082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P01AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P01AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P01AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P01AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P01AtanPositive.lo) = q11EdgeEndpoint0082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P01AtanPositive.hi) = q11EdgeEndpoint0082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P01 : EV := ⟨⟨((-650576200379 : Rat) / 1099511627776), ((-81322025047 : Rat) / 137438953472)⟩, ⟨((194812902467 : Rat) / 274877906944), ((779251609869 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P01AtU_exact : edge q11EdgeEndpoint0082P01U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P01 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P01U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P01LogArgument q11EdgeEndpoint0082P01AtanArgument q11EdgeEndpoint0082P01LogValue q11EdgeEndpoint0082P01AtanValue q11EdgeEndpoint0082P01
    q11EdgeEndpoint0082P01LogArgument_exact q11EdgeEndpoint0082P01AtanArgument_exact q11EdgeEndpoint0082P01LogValue_exact q11EdgeEndpoint0082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P01U = N3.frac (10157) (5000) := by simp only [q11EdgeEndpoint0082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (5000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5000 ≤ (10157 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P01LogValue.lo = N3.frac (194812902467) (137438953472) := by simp only [q11EdgeEndpoint0082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P01LogValue.hi = N3.frac (779251609869) (549755813888) := by simp only [q11EdgeEndpoint0082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (194812902467 : Int) * (274877906944 : Int) = (194812902467 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) = N3.frac (194812902467) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (779251609869 : Int) * (1099511627776 : Int) = (779251609869 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) = N3.frac (779251609869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P01AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P01AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((194812902467 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80065004477 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80065004477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (10157 : Int) * (-80065004477 : Int) * (1374389534720000 : Int) = (-813220250472889 : Int) * 5000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) - (1 : Rat))) = N3.frac (-813220250472889) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-813220250472889 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (-813220250472889 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.lo)) = N3.frac (-813220250472889) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((779251609869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320260017907 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320260017907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (10157 : Int) * (-320260017907 : Int) * (5497558138880000 : Int) = (-3252881001881399 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3252881001881399) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3252881001881399 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (-3252881001881399 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.hi)) = N3.frac (-3252881001881399) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (-650576200379 : Int) * 1374389534720000 ≤ (-813220250472889 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-813220250472889 : Int) * 1099511627776 < ((-650576200379 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.lo))) = N3.frac (-650576200379) 1099511627776 := root129_rdn_cert (-650576200379 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt83 : ((-650576200376 : Int)-1) * 5497558138880000 < (-3252881001881399 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-3252881001881399 : Int) * 1099511627776 ≤ (-650576200376 : Int) * 5497558138880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.hi))) = N3.frac (-650576200376) 1099511627776 := root129_rup_cert (-650576200376 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P01.g.lo = N3.frac (-650576200379) (1099511627776) := by simp only [q11EdgeEndpoint0082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-650576200379 : Int) * 1099511627776 = (-650576200379 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.lo))) = q11EdgeEndpoint0082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P01.g.hi = N3.frac (-81322025047) (137438953472) := by simp only [q11EdgeEndpoint0082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-650576200376 : Int) * 137438953472 = (-81322025047 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P01AtanValue.hi))) = q11EdgeEndpoint0082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P01.l.lo = N3.frac (194812902467) (274877906944) := by simp only [q11EdgeEndpoint0082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (194812902467 : Int) * 274877906944 = (194812902467 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.lo) = q11EdgeEndpoint0082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P01.l.hi = N3.frac (779251609869) (1099511627776) := by simp only [q11EdgeEndpoint0082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (779251609869 : Int) * 1099511627776 = (779251609869 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P01LogValue.hi) = q11EdgeEndpoint0082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P01.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P01AtanValue.lo = q11EdgeEndpoint0082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P01.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P01AtanValue.hi = q11EdgeEndpoint0082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P01_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 1) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P01 := by
  rw [q11EdgeEndpoint0082P01U_exact]
  exact q11EdgeEndpoint0082P01AtU_exact

end Li2Lean.P0.Q11Data
end
