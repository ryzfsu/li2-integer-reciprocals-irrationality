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

def q11EdgeEndpoint0082P03U : Rat := ((8907 : Rat) / 5000)
def q11EdgeEndpoint0082P03LogArgument : Rat := ((79334649 : Rat) / 25000000)
def q11EdgeEndpoint0082P03AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P03U_exact : q11EdgeEndpoint0082X - pinnedEdge 3 = q11EdgeEndpoint0082P03U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (20 : Int) * 625) * (5000 : Int) = (8907 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 3) = N3.frac (8907) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P03U = N3.frac (8907) (5000) := by simp only [q11EdgeEndpoint0082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8907 : Int) * 5000 = (8907 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 3) = q11EdgeEndpoint0082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P03LogArgument_exact : q11EdgeEndpoint0082P03U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P03LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P03U = N3.frac (8907) (5000) := by simp only [q11EdgeEndpoint0082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8907 : Int) * (8907 : Int) * (25000000 : Int) = (79334649 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03U * q11EdgeEndpoint0082P03U) = N3.frac (79334649) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03U ^ 2) = (q11EdgeEndpoint0082P03U * q11EdgeEndpoint0082P03U) := pow_two q11EdgeEndpoint0082P03U
  have hBridge8 : (q11EdgeEndpoint0082P03U ^ 2) = N3.frac (79334649) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((79334649 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (79334649 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P03U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (79334649) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P03LogArgument = N3.frac (79334649) (25000000) := by simp only [q11EdgeEndpoint0082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (79334649 : Int) * 25000000 = (79334649 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P03U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P03AtanArgument_exact : q11EdgeEndpoint0082P03U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P03AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P03U = N3.frac (8907) (5000) := by simp only [q11EdgeEndpoint0082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P03U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P03U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P03U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P03AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P03LogK : Int := 2
def q11EdgeEndpoint0082P03LogDown : Rat := ((436146845305 : Rat) / 549755813888)
def q11EdgeEndpoint0082P03LogUp : Rat := ((872293690611 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P03LogY : Rat := ((-113608968583 : Rat) / 985902659193)
theorem q11EdgeEndpoint0082P03LogK_exact : logRed q11EdgeEndpoint0082P03LogArgument = q11EdgeEndpoint0082P03LogK := by
  have hBridge1 : q11EdgeEndpoint0082P03LogArgument = N3.frac (79334649) (25000000) := by simp only [q11EdgeEndpoint0082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8332151 : Int) * 79334649 + (26441131 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P03LogArgument.num = (79334649 : Int) ∧ q11EdgeEndpoint0082P03LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-8332151) (26441131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 26 ≤ 79334649 := by decide +kernel
  have hInt6 : (79334649 : Nat) < 2 ^ (26 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 79334649 = 26 := N3.log2 hInt5 hInt6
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
  have hInt21 : (79334649 : Int) * 1 * (100000000 : Int) = (79334649 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P03LogArgument / pow2z (2 : Int)) = N3.frac (79334649) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (79334649 : Int) * 3 ≤ (4 : Int) * 100000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 100000000 ≤ (79334649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (26 : Int) - 24 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79334649 : Int) - (Nat.log2 25000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P03LogDown_exact : rdn (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK) = q11EdgeEndpoint0082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P03LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogArgument = N3.frac (79334649) (25000000) := by simp only [q11EdgeEndpoint0082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79334649 : Int) * 1 * (100000000 : Int) = (79334649 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK) = N3.frac (79334649) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : (872293690610 : Int) * 100000000 ≤ (79334649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (79334649 : Int) * 1099511627776 < ((872293690610 : Int)+1) * 100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK)) = N3.frac (872293690610) 1099511627776 := root129_rdn_cert (872293690610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P03LogDown = N3.frac (436146845305) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (872293690610 : Int) * 549755813888 = (436146845305 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK)) = q11EdgeEndpoint0082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P03LogUp_exact : rup (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK) = q11EdgeEndpoint0082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeEndpoint0082P03LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogArgument = N3.frac (79334649) (25000000) := by simp only [q11EdgeEndpoint0082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79334649 : Int) * 1 * (100000000 : Int) = (79334649 : Int) * 25000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK) = N3.frac (79334649) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : ((872293690611 : Int)-1) * 100000000 < (79334649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (79334649 : Int) * 1099511627776 ≤ (872293690611 : Int) * 100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK)) = N3.frac (872293690611) 1099511627776 := root129_rup_cert (872293690611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P03LogUp = N3.frac (872293690611) (1099511627776) := by simp only [q11EdgeEndpoint0082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (872293690611 : Int) * 1099511627776 = (872293690611 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P03LogArgument / pow2z q11EdgeEndpoint0082P03LogK)) = q11EdgeEndpoint0082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P03LogY_exact : logCoordinate q11EdgeEndpoint0082P03LogDown = q11EdgeEndpoint0082P03LogY := by
  have hBridge1 : q11EdgeEndpoint0082P03LogDown = N3.frac (436146845305) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((436146845305 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113608968583 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P03LogDown - (1 : Rat)) = N3.frac (-113608968583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((436146845305 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985902659193 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P03LogDown + (1 : Rat)) = N3.frac (985902659193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-113608968583 : Int) * 549755813888 * (985902659193 : Int) = (-113608968583 : Int) * 549755813888 * (985902659193 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P03LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P03LogDown + (1 : Rat))) = N3.frac (-113608968583) (985902659193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P03LogDown = ((q11EdgeEndpoint0082P03LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P03LogDown = N3.frac (-113608968583) (985902659193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-113608968583 : Int) * 985902659193 = (-113608968583 : Int) * 985902659193 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P03LogDown = q11EdgeEndpoint0082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P03LogH0 : Rat := ((10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956 : Rat) / 10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905)
def q11EdgeEndpoint0082P03LogH1 : Rat := ((3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459 : Rat) / 10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345)
def q11EdgeEndpoint0082P03LogH2 : Rat := ((2163333149201163433170151683234847693321172176254623884512896040058048096 : Rat) / 10713984596246853739576583143773087072519701691474838335671254538324497905)
def q11EdgeEndpoint0082P03LogH3 : Rat := ((318218541004036190655390201978075157090752590327 : Rat) / 2204514386278103876214111898532279690378160726669)
def q11EdgeEndpoint0082P03LogH4 : Rat := ((36391271269779641450420 : Rat) / 324001351134609569137083)
def q11EdgeEndpoint0082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P03LogP1 : Rat := ((12906997742493081027889 : Rat) / 972004053403828707411249)
def q11EdgeEndpoint0082P03LogP2 : Rat := ((166590590724721489991415852953340072795796321 : Rat) / 944791879833473089806047956513834153019211740001)
def q11EdgeEndpoint0082P03LogP3 : Rat := ((2150184378404569074609261395179979305494141341688832517956964596369 : Rat) / 918341536821158891963707126609121749073117287840700428771821817570671249)
def q11EdgeEndpoint0082P03LogP4 : Rat := ((27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041 : Rat) / 892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001)
def q11EdgeEndpoint0082P03LogP5 : Rat := ((358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449 : Rat) / 867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249)
def q11EdgeEndpoint0082P03LogP6 : Rat := ((4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161 : Rat) / 843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001)
theorem q11EdgeEndpoint0082P03LogH6_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 6 0 = q11EdgeEndpoint0082P03LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P03LogH5_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 5 1 = q11EdgeEndpoint0082P03LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12906997742493081027889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 972004053403828707411249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH6)) = q11EdgeEndpoint0082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 5 0 q11EdgeEndpoint0082P03LogH6 q11EdgeEndpoint0082P03LogH5 q11EdgeEndpoint0082P03LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P03LogH4_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 4 2 = q11EdgeEndpoint0082P03LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH4 = N3.frac (36391271269779641450420) (324001351134609569137083) := by simp only [q11EdgeEndpoint0082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12906997742493081027889 : Int) * (1 : Int) * (972004053403828707411249 : Int) = (1173363431135734638899 : Int) * 972004053403828707411249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH5) = N3.frac (1173363431135734638899) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (324001351134609569137083 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 972004053403828707411249 + (1173363431135734638899 : Int) * 9) * (324001351134609569137083 : Int) = (36391271269779641450420 : Int) * 9 * 972004053403828707411249 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH5)) = N3.frac (36391271269779641450420) (324001351134609569137083) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324001351134609569137083 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (324001351134609569137083 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36391271269779641450420 : Int) * 324001351134609569137083 = (36391271269779641450420 : Int) * 324001351134609569137083 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH5)) = q11EdgeEndpoint0082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 4 1 q11EdgeEndpoint0082P03LogH5 q11EdgeEndpoint0082P03LogH4 q11EdgeEndpoint0082P03LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P03LogH3_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 3 3 = q11EdgeEndpoint0082P03LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH3 = N3.frac (318218541004036190655390201978075157090752590327) (2204514386278103876214111898532279690378160726669) := by simp only [q11EdgeEndpoint0082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P03LogH4 = N3.frac (36391271269779641450420) (324001351134609569137083) := by simp only [q11EdgeEndpoint0082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (324001351134609569137083 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (314930626611157696602015985504611384339737246667 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12906997742493081027889 : Int) * (36391271269779641450420 : Int) * (314930626611157696602015985504611384339737246667 : Int) = (469702056125499150482030924780538964430763380 : Int) * 972004053403828707411249 * 324001351134609569137083 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH4) = N3.frac (469702056125499150482030924780538964430763380) (314930626611157696602015985504611384339737246667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (314930626611157696602015985504611384339737246667 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2204514386278103876214111898532279690378160726669 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 314930626611157696602015985504611384339737246667 + (469702056125499150482030924780538964430763380 : Int) * 7) * (2204514386278103876214111898532279690378160726669 : Int) = (318218541004036190655390201978075157090752590327 : Int) * 7 * 314930626611157696602015985504611384339737246667 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH4)) = N3.frac (318218541004036190655390201978075157090752590327) (2204514386278103876214111898532279690378160726669) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2204514386278103876214111898532279690378160726669 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2204514386278103876214111898532279690378160726669 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (318218541004036190655390201978075157090752590327 : Int) * 2204514386278103876214111898532279690378160726669 = (318218541004036190655390201978075157090752590327 : Int) * 2204514386278103876214111898532279690378160726669 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH4)) = q11EdgeEndpoint0082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 3 2 q11EdgeEndpoint0082P03LogH4 q11EdgeEndpoint0082P03LogH3 q11EdgeEndpoint0082P03LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P03LogH2_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 2 4 = q11EdgeEndpoint0082P03LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH2 = N3.frac (2163333149201163433170151683234847693321172176254623884512896040058048096) (10713984596246853739576583143773087072519701691474838335671254538324497905) := by simp only [q11EdgeEndpoint0082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P03LogH3 = N3.frac (318218541004036190655390201978075157090752590327) (2204514386278103876214111898532279690378160726669) := by simp only [q11EdgeEndpoint0082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2204514386278103876214111898532279690378160726669 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2142796919249370747915316628754617414503940338294967667134250907664899581 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12906997742493081027889 : Int) * (318218541004036190655390201978075157090752590327 : Int) * (2142796919249370747915316628754617414503940338294967667134250907664899581 : Int) = (4107245990358537050967010896046055763446367591931243475729026478629703 : Int) * 972004053403828707411249 * 2204514386278103876214111898532279690378160726669 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH3) = N3.frac (4107245990358537050967010896046055763446367591931243475729026478629703) (2142796919249370747915316628754617414503940338294967667134250907664899581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2142796919249370747915316628754617414503940338294967667134250907664899581 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10713984596246853739576583143773087072519701691474838335671254538324497905 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2142796919249370747915316628754617414503940338294967667134250907664899581 + (4107245990358537050967010896046055763446367591931243475729026478629703 : Int) * 5) * (10713984596246853739576583143773087072519701691474838335671254538324497905 : Int) = (2163333149201163433170151683234847693321172176254623884512896040058048096 : Int) * 5 * 2142796919249370747915316628754617414503940338294967667134250907664899581 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH3)) = N3.frac (2163333149201163433170151683234847693321172176254623884512896040058048096) (10713984596246853739576583143773087072519701691474838335671254538324497905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10713984596246853739576583143773087072519701691474838335671254538324497905 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10713984596246853739576583143773087072519701691474838335671254538324497905 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2163333149201163433170151683234847693321172176254623884512896040058048096 : Int) * 10713984596246853739576583143773087072519701691474838335671254538324497905 = (2163333149201163433170151683234847693321172176254623884512896040058048096 : Int) * 10713984596246853739576583143773087072519701691474838335671254538324497905 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH3)) = q11EdgeEndpoint0082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 2 3 q11EdgeEndpoint0082P03LogH3 q11EdgeEndpoint0082P03LogH2 q11EdgeEndpoint0082P03LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P03LogH1_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 1 5 = q11EdgeEndpoint0082P03LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH1 = N3.frac (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459) (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345) := by simp only [q11EdgeEndpoint0082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P03LogH2 = N3.frac (2163333149201163433170151683234847693321172176254623884512896040058048096) (10713984596246853739576583143773087072519701691474838335671254538324497905) := by simp only [q11EdgeEndpoint0082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10713984596246853739576583143773087072519701691474838335671254538324497905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12906997742493081027889 : Int) * (2163333149201163433170151683234847693321172176254623884512896040058048096 : Int) * (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) = (27922136072999864068574572742171896983213759988918820711341194982074677131507419306402679349344 : Int) * 972004053403828707411249 * 10713984596246853739576583143773087072519701691474838335671254538324497905 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH2) = N3.frac (27922136072999864068574572742171896983213759988918820711341194982074677131507419306402679349344) (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 + (27922136072999864068574572742171896983213759988918820711341194982074677131507419306402679349344 : Int) * 3) * (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) = (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459 : Int) * 3 * 10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH2)) = N3.frac (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459) (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459 : Int) * 10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 = (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459 : Int) * 10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH2)) = q11EdgeEndpoint0082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 1 4 q11EdgeEndpoint0082P03LogH2 q11EdgeEndpoint0082P03LogH1 q11EdgeEndpoint0082P03LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P03LogH0_exact : hsum (q11EdgeEndpoint0082P03LogY ^ 2) 0 6 = q11EdgeEndpoint0082P03LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge8 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P03LogH0 = N3.frac (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956) (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905) := by simp only [q11EdgeEndpoint0082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P03LogH1 = N3.frac (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459) (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345) := by simp only [q11EdgeEndpoint0082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12906997742493081027889 : Int) * (3499267621292374855432922829186228896578569113872946507835636386945923437410154305316992770660459 : Int) * (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) = (45165039288399815856455851565081671430341502792077656585438644507276780665097486016574499326096669695019219165128541051 : Int) * 972004053403828707411249 * 10414036455658124974093044769332170998786066061652083061372885575891546280835940658031770273933345 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH1) = N3.frac (45165039288399815856455851565081671430341502792077656585438644507276780665097486016574499326096669695019219165128541051) (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 + (45165039288399815856455851565081671430341502792077656585438644507276780665097486016574499326096669695019219165128541051 : Int) * 1) * (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) = (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956 : Int) * 1 * 10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH1)) = N3.frac (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956) (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956 : Int) * 10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 = (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956 : Int) * 10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P03LogY ^ 2) * q11EdgeEndpoint0082P03LogH1)) = q11EdgeEndpoint0082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 0 5 q11EdgeEndpoint0082P03LogH1 q11EdgeEndpoint0082P03LogH0 q11EdgeEndpoint0082P03LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P03LogP0_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P03LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P03LogP1_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P03LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP1 = N3.frac (12906997742493081027889) (972004053403828707411249) := by simp only [q11EdgeEndpoint0082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge10 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12906997742493081027889 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 1 * 972004053403828707411249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogP0 * (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12906997742493081027889 : Int) * 972004053403828707411249 = (12906997742493081027889 : Int) * 972004053403828707411249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03LogP0 * (q11EdgeEndpoint0082P03LogY ^ 2)) = q11EdgeEndpoint0082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 0 q11EdgeEndpoint0082P03LogP0 q11EdgeEndpoint0082P03LogP1 q11EdgeEndpoint0082P03LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P03LogP2_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P03LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP2 = N3.frac (166590590724721489991415852953340072795796321) (944791879833473089806047956513834153019211740001) := by simp only [q11EdgeEndpoint0082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03LogP1 = N3.frac (12906997742493081027889) (972004053403828707411249) := by simp only [q11EdgeEndpoint0082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge10 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge9.trans hBridge8
  have hInt11 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (944791879833473089806047956513834153019211740001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12906997742493081027889 : Int) * (12906997742493081027889 : Int) * (944791879833473089806047956513834153019211740001 : Int) = (166590590724721489991415852953340072795796321 : Int) * 972004053403828707411249 * 972004053403828707411249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogP1 * (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (166590590724721489991415852953340072795796321) (944791879833473089806047956513834153019211740001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944791879833473089806047956513834153019211740001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (944791879833473089806047956513834153019211740001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (166590590724721489991415852953340072795796321 : Int) * 944791879833473089806047956513834153019211740001 = (166590590724721489991415852953340072795796321 : Int) * 944791879833473089806047956513834153019211740001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03LogP1 * (q11EdgeEndpoint0082P03LogY ^ 2)) = q11EdgeEndpoint0082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 1 q11EdgeEndpoint0082P03LogP1 q11EdgeEndpoint0082P03LogP2 q11EdgeEndpoint0082P03LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P03LogP3_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P03LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP3 = N3.frac (2150184378404569074609261395179979305494141341688832517956964596369) (918341536821158891963707126609121749073117287840700428771821817570671249) := by simp only [q11EdgeEndpoint0082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03LogP2 = N3.frac (166590590724721489991415852953340072795796321) (944791879833473089806047956513834153019211740001) := by simp only [q11EdgeEndpoint0082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge10 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge9.trans hBridge8
  have hInt11 : (944791879833473089806047956513834153019211740001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (918341536821158891963707126609121749073117287840700428771821817570671249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (166590590724721489991415852953340072795796321 : Int) * (12906997742493081027889 : Int) * (918341536821158891963707126609121749073117287840700428771821817570671249 : Int) = (2150184378404569074609261395179979305494141341688832517956964596369 : Int) * 944791879833473089806047956513834153019211740001 * 972004053403828707411249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogP2 * (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (2150184378404569074609261395179979305494141341688832517956964596369) (918341536821158891963707126609121749073117287840700428771821817570671249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918341536821158891963707126609121749073117287840700428771821817570671249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (918341536821158891963707126609121749073117287840700428771821817570671249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2150184378404569074609261395179979305494141341688832517956964596369 : Int) * 918341536821158891963707126609121749073117287840700428771821817570671249 = (2150184378404569074609261395179979305494141341688832517956964596369 : Int) * 918341536821158891963707126609121749073117287840700428771821817570671249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03LogP2 * (q11EdgeEndpoint0082P03LogY ^ 2)) = q11EdgeEndpoint0082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 2 q11EdgeEndpoint0082P03LogP2 q11EdgeEndpoint0082P03LogP3 q11EdgeEndpoint0082P03LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P03LogP4_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P03LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP4 = N3.frac (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041) (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001) := by simp only [q11EdgeEndpoint0082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03LogP3 = N3.frac (2150184378404569074609261395179979305494141341688832517956964596369) (918341536821158891963707126609121749073117287840700428771821817570671249) := by simp only [q11EdgeEndpoint0082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge10 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge9.trans hBridge8
  have hInt11 : (918341536821158891963707126609121749073117287840700428771821817570671249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2150184378404569074609261395179979305494141341688832517956964596369 : Int) * (12906997742493081027889 : Int) * (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 : Int) = (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041 : Int) * 918341536821158891963707126609121749073117287840700428771821817570671249 * 972004053403828707411249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogP3 * (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041) (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041 : Int) * 892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 = (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041 : Int) * 892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03LogP3 * (q11EdgeEndpoint0082P03LogY ^ 2)) = q11EdgeEndpoint0082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 3 q11EdgeEndpoint0082P03LogP3 q11EdgeEndpoint0082P03LogP4 q11EdgeEndpoint0082P03LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P03LogP5_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P03LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP5 = N3.frac (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449) (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249) := by simp only [q11EdgeEndpoint0082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03LogP4 = N3.frac (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041) (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001) := by simp only [q11EdgeEndpoint0082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge10 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge9.trans hBridge8
  have hInt11 : (892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27752424918011661731919361813078198719394040917513411333714095603655212552242008517135041 : Int) * (12906997742493081027889 : Int) * (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 : Int) = (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449 : Int) * 892631696199267854922260980228471799895948519570178548117675906504989681214509199259866023480001 * 972004053403828707411249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogP4 * (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449) (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449 : Int) * 867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 = (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449 : Int) * 867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03LogP4 * (q11EdgeEndpoint0082P03LogY ^ 2)) = q11EdgeEndpoint0082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 4 q11EdgeEndpoint0082P03LogP4 q11EdgeEndpoint0082P03LogP5 q11EdgeEndpoint0082P03LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P03LogP6_exact : (q11EdgeEndpoint0082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P03LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P03LogP6 = N3.frac (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161) (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001) := by simp only [q11EdgeEndpoint0082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03LogP5 = N3.frac (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449) (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249) := by simp only [q11EdgeEndpoint0082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge10 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge9.trans hBridge8
  have hInt11 : (867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (358200485765485247308536498964345101824299670638296625513793877952320564018615989119019007167192260685700158449 : Int) * (12906997742493081027889 : Int) * (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 : Int) = (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161 : Int) * 867641626902423354687514717336000398726208176697485791136034833633513737767489874973842316046056883385634086478833931249 * 972004053403828707411249 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03LogP5 * (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161) (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161 : Int) * 843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 = (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161 : Int) * 843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03LogP5 * (q11EdgeEndpoint0082P03LogY ^ 2)) = q11EdgeEndpoint0082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03LogY ^ 2) 5 q11EdgeEndpoint0082P03LogP5 q11EdgeEndpoint0082P03LogP6 q11EdgeEndpoint0082P03LogP5_exact hBridge19
def q11EdgeEndpoint0082P03LogPositive : QI := ⟨((634857543303 : Rat) / 549755813888), ((1269715086611 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082P03LogPositive_exact : logPos q11EdgeEndpoint0082P03LogArgument q11EdgeEndpoint0082P03LogK = q11EdgeEndpoint0082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P03LogArgument q11EdgeEndpoint0082P03LogK q11EdgeEndpoint0082P03LogDown q11EdgeEndpoint0082P03LogUp q11EdgeEndpoint0082P03LogY q11EdgeEndpoint0082P03LogH0 q11EdgeEndpoint0082P03LogP6 q11EdgeEndpoint0082P03LogPositive
    q11EdgeEndpoint0082P03LogDown_exact q11EdgeEndpoint0082P03LogUp_exact q11EdgeEndpoint0082P03LogY_exact q11EdgeEndpoint0082P03LogH0_exact q11EdgeEndpoint0082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03LogDown = N3.frac (436146845305) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P03LogUp = N3.frac (872293690611) (1099511627776) := by simp only [q11EdgeEndpoint0082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P03LogY = N3.frac (-113608968583) (985902659193) := by simp only [q11EdgeEndpoint0082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P03LogH0 = N3.frac (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956) (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905) := by simp only [q11EdgeEndpoint0082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P03LogP6 = N3.frac (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161) (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001) := by simp only [q11EdgeEndpoint0082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (436146845305 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985902659193 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-113608968583 : Int) * 1 < (0 : Int) * 985902659193 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082P03LogY) = N3.frac (113608968583) (985902659193) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113608968583) (985902659193))
  have hInt18 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-113608968583 : Int) * (10167650686483338953877460887151752989902770230929411886505845036898270387952479360711401519863426975860750228084857738956 : Int) * (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) = (-1155136307403604037964004539960234813783240139390327209904709310442842076271932449388017539800062525751278672045302687123076619219348 : Int) * 985902659193 * 10122485647194939138021005035586671318472428728137334229920406392390993607287381874694827020537330306165731008919729197905 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0) = N3.frac (-1155136307403604037964004539960234813783240139390327209904709310442842076271932449388017539800062525751278672045302687123076619219348) (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1155136307403604037964004539960234813783240139390327209904709310442842076271932449388017539800062525751278672045302687123076619219348 : Int) * (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) = (-2310272614807208075928009079920469627566480278780654419809418620885684152543864898776035079600125051502557344090605374246153238438696 : Int) * 1 * 9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) = N3.frac (-2310272614807208075928009079920469627566480278780654419809418620885684152543864898776035079600125051502557344090605374246153238438696) (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (831462169271257904050400545190626942007915218852443492382056376029148826731170299907089480128022218431545885593534943491369821591687368112825912539880119193 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (113608968583 : Int) * (4623292861135043092257176748199146115388608596429086294908652625420446691537248655763406295208008656763534734767275900249683087984161 : Int) * (831462169271257904050400545190626942007915218852443492382056376029148826731170299907089480128022218431545885593534943491369821591687368112825912539880119193 : Int) = (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * 985902659193 * 843351178251047932966319643659797909908643650630498266878464936284957411833264483997369394169095070223266876330074322641283673951344540435220001 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) = N3.frac (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863) (831462169271257904050400545190626942007915218852443492382056376029148826731170299907089480128022218431545885593534943491369821591687368112825912539880119193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (985902659193 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-113608968583 : Int) * (-113608968583 : Int) * (972004053403828707411249 : Int) = (12906997742493081027889 : Int) * 985902659193 * 985902659193 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) = N3.frac (12906997742493081027889) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082P03LogY ^ 2) = (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogY) := pow_two q11EdgeEndpoint0082P03LogY
  have hBridge39 : (q11EdgeEndpoint0082P03LogY ^ 2) = N3.frac (12906997742493081027889) (972004053403828707411249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 972004053403828707411249 - (12906997742493081027889 : Int) * 1) * (972004053403828707411249 : Int) = (959097055661335626383360 : Int) * 1 * 972004053403828707411249 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2)) = N3.frac (959097055661335626383360) (972004053403828707411249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (831462169271257904050400545190626942007915218852443492382056376029148826731170299907089480128022218431545885593534943491369821591687368112825912539880119193 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (972004053403828707411249 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (820421391916295637317873390601151433693750589669127259532851810825187545363984725489025798665280623769009494321778783148486835006145781324560389360865771520 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (959097055661335626383360 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * 972004053403828707411249 * (820421391916295637317873390601151433693750589669127259532851810825187545363984725489025798665280623769009494321778783148486835006145781324560389360865771520 : Int) = (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * 831462169271257904050400545190626942007915218852443492382056376029148826731170299907089480128022218431545885593534943491369821591687368112825912539880119193 * (959097055661335626383360 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))) = N3.frac (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863) (820421391916295637317873390601151433693750589669127259532851810825187545363984725489025798665280623769009494321778783148486835006145781324560389360865771520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (820421391916295637317873390601151433693750589669127259532851810825187545363984725489025798665280623769009494321778783148486835006145781324560389360865771520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * (410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 : Int) = (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * 1 * 820421391916295637317873390601151433693750589669127259532851810825187545363984725489025798665280623769009494321778783148486835006145781324560389360865771520 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2)))) = N3.frac (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863) (410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeEndpoint0082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeEndpoint0082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((872293690611 : Int) * 549755813888 - (436146845305 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082P03LogUp - q11EdgeEndpoint0082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (872293690610 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (436146845305 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (872293690610 : Int) = (1 : Int) * 1099511627776 * (436146845305 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P03LogUp - q11EdgeEndpoint0082P03LogDown) / q11EdgeEndpoint0082P03LogDown) = N3.frac (1) (872293690610) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2310272614807208075928009079920469627566480278780654419809418620885684152543864898776035079600125051502557344090605374246153238438696 : Int) * 410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 - (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * 9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665) * (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 : Int) = (-664732698794659206301260244761793804688179271549878568454042034828450162447620036576686954451106893240088081277099045868716444416541106398409768984420646609 : Int) * 9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 * 410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) = N3.frac (-664732698794659206301260244761793804688179271549878568454042034828450162447620036576686954451106893240088081277099045868716444416541106398409768984420646609) (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-664732698794659206301260244761793804688179271549878568454042034828450162447620036576686954451106893240088081277099045868716444416541106398409768984420646609 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320) * (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 : Int) = (316236183543230474864322525758802350638239921250382672753407295640130917401884584138402707634697228143644711193063668177514422348808474973656788609944672380398755105342463 : Int) * 2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogK : Rat) * L2.lo)) = N3.frac (316236183543230474864322525758802350638239921250382672753407295640130917401884584138402707634697228143644711193063668177514422348808474973656788609944672380398755105342463) (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2310272614807208075928009079920469627566480278780654419809418620885684152543864898776035079600125051502557344090605374246153238438696 : Int) * 410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 + (525247533410699292388596763742434892850610926867795790865672988976251995344681574506883807673351078936240448142204685567959287798498971850613863 : Int) * 9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665) * (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 : Int) = (-664732698787305740833510454668353449995785183049970015477892893756330740601952508641861412408010519932661166171991679594725578818589676369230783378512052527 : Int) * 9979785517212466117426700116075342849709230865723764678980751526993516398808093333616499474908903172573783045462699818495984464590665 * 410210695958147818658936695300575716846875294834563629766425905412593772681992362744512899332640311884504747160889391574243417503072890662280194680432885760 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) = N3.frac (-664732698787305740833510454668353449995785183049970015477892893756330740601952508641861412408010519932661166171991679594725578818589676369230783378512052527) (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (872293690610 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (574294974341406946122511373420806003585625412768389081672996267577631281754789307842318059065696436638306646025245148203940784504302046927192272552606040064 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-664732698787305740833510454668353449995785183049970015477892893756330740601952508641861412408010519932661166171991679594725578818589676369230783378512052527 : Int) * 872293690610 + (1 : Int) * 2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320) * (574294974341406946122511373420806003585625412768389081672996267577631281754789307842318059065696436638306646025245148203940784504302046927192272552606040064 : Int) = (-132946539756802774753568953212462025330857624108313538358130683660072974108149515399229184304352847293016944990602853668798377942406364495999255281241351843 : Int) * 2871474871707034730612556867104030017928127063841945408364981337888156408773946539211590295328482183191533230126225741019703922521510234635961362763030200320 * 872293690610 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogUp - q11EdgeEndpoint0082P03LogDown) / q11EdgeEndpoint0082P03LogDown)) = N3.frac (-132946539756802774753568953212462025330857624108313538358130683660072974108149515399229184304352847293016944990602853668798377942406364495999255281241351843) (574294974341406946122511373420806003585625412768389081672996267577631281754789307842318059065696436638306646025245148203940784504302046927192272552606040064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (574294974341406946122511373420806003585625412768389081672996267577631281754789307842318059065696436638306646025245148203940784504302046927192272552606040064 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-132946539756802774753568953212462025330857624108313538358130683660072974108149515399229184304352847293016944990602853668798377942406364495999255281241351843 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 574294974341406946122511373420806003585625412768389081672996267577631281754789307842318059065696436638306646025245148203940784504302046927192272552606040064) * (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 : Int) = (316236183544245692887542438139297207233767213954251437315942092417452654951056262896672718177270255740445185065700629341140866322803849214575224700724635669971654230014977 : Int) * 574294974341406946122511373420806003585625412768389081672996267577631281754789307842318059065696436638306646025245148203940784504302046927192272552606040064 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogUp - q11EdgeEndpoint0082P03LogDown) / q11EdgeEndpoint0082P03LogDown)) + ((q11EdgeEndpoint0082P03LogK : Rat) * L2.hi)) = N3.frac (316236183544245692887542438139297207233767213954251437315942092417452654951056262896672718177270255740445185065700629341140866322803849214575224700724635669971654230014977) (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1269715086606 : Int) * 273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 ≤ (316236183543230474864322525758802350638239921250382672753407295640130917401884584138402707634697228143644711193063668177514422348808474973656788609944672380398755105342463 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (316236183543230474864322525758802350638239921250382672753407295640130917401884584138402707634697228143644711193063668177514422348808474973656788609944672380398755105342463 : Int) * 1099511627776 < ((1269715086606 : Int)+1) * 273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogK : Rat) * L2.lo))) = N3.frac (1269715086606) 1099511627776 := root129_rdn_cert (1269715086606 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1269715086611 : Int)-1) * 273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 < (316236183544245692887542438139297207233767213954251437315942092417452654951056262896672718177270255740445185065700629341140866322803849214575224700724635669971654230014977 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (316236183544245692887542438139297207233767213954251437315942092417452654951056262896672718177270255740445185065700629341140866322803849214575224700724635669971654230014977 : Int) * 1099511627776 ≤ (1269715086611 : Int) * 273845183535293076573615729055788995545208650955385723911760457791152611615557340546759633572433679885056803715345930196733848812247298682781349445632000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogUp - q11EdgeEndpoint0082P03LogDown) / q11EdgeEndpoint0082P03LogDown)) + ((q11EdgeEndpoint0082P03LogK : Rat) * L2.hi))) = N3.frac (1269715086611) 1099511627776 := root129_rup_cert (1269715086611 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082P03LogPositive.lo = N3.frac (634857543303) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082P03LogPositive.hi = N3.frac (1269715086611) (1099511627776) := by simp only [q11EdgeEndpoint0082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1269715086606 : Int) * 549755813888 = (634857543303 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1269715086611 : Int) * 1099511627776 = (1269715086611 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P03LogY * q11EdgeEndpoint0082P03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082P03LogY) * q11EdgeEndpoint0082P03LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P03LogY ^ 2))))) + ((q11EdgeEndpoint0082P03LogUp - q11EdgeEndpoint0082P03LogDown) / q11EdgeEndpoint0082P03LogDown)) + ((q11EdgeEndpoint0082P03LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082P03LogValue : QI := ⟨((634857543303 : Rat) / 549755813888), ((1269715086611 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082P03LogValue_exact : logI q11EdgeEndpoint0082P03LogArgument = q11EdgeEndpoint0082P03LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P03LogArgument q11EdgeEndpoint0082P03LogK q11EdgeEndpoint0082P03LogPositive q11EdgeEndpoint0082P03LogValue q11EdgeEndpoint0082P03LogK_exact q11EdgeEndpoint0082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03LogArgument = N3.frac (79334649) (25000000) := by simp only [q11EdgeEndpoint0082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (79334649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P03LogPositive.lo = N3.frac (634857543303) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P03LogPositive.hi = N3.frac (1269715086611) (1099511627776) := by simp only [q11EdgeEndpoint0082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P03LogValue.lo = N3.frac (634857543303) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P03LogValue.hi = N3.frac (1269715086611) (1099511627776) := by simp only [q11EdgeEndpoint0082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (634857543303 : Int) * 549755813888 = (634857543303 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P03LogPositive.lo = q11EdgeEndpoint0082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1269715086611 : Int) * 1099511627776 = (1269715086611 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P03LogPositive.hi = q11EdgeEndpoint0082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P03AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P03AtanArgument = q11EdgeEndpoint0082P03AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P03AtanArgument = q11EdgeEndpoint0082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P03AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P03AtanMagnitude = q11EdgeEndpoint0082P03AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P03AtanMagnitude = q11EdgeEndpoint0082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P03AtanIndex_exact : atIdx q11EdgeEndpoint0082P03AtanReduced = q11EdgeEndpoint0082P03AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P03AtanIndex]
theorem q11EdgeEndpoint0082P03AtanRatio_exact : (q11EdgeEndpoint0082P03AtanReduced - (q11EdgeEndpoint0082P03AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P03AtanReduced * ((q11EdgeEndpoint0082P03AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P03AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P03AtanReduced - ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P03AtanReduced * ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P03AtanReduced * ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P03AtanReduced - ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P03AtanReduced * ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P03AtanReduced - ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P03AtanReduced * ((q11EdgeEndpoint0082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P03AtanDown_exact : rdn q11EdgeEndpoint0082P03AtanRatio = q11EdgeEndpoint0082P03AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P03AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P03AtanRatio) = q11EdgeEndpoint0082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P03AtanUp_exact : rup q11EdgeEndpoint0082P03AtanRatio = q11EdgeEndpoint0082P03AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P03AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P03AtanRatio) = q11EdgeEndpoint0082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P03AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P03AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P03AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P03AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P03AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P03AtanH6_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P03AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P03AtanH5_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P03AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH6)) = q11EdgeEndpoint0082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P03AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P03AtanH6 q11EdgeEndpoint0082P03AtanH5 q11EdgeEndpoint0082P03AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P03AtanH4_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P03AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH5)) = q11EdgeEndpoint0082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P03AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P03AtanH5 q11EdgeEndpoint0082P03AtanH4 q11EdgeEndpoint0082P03AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P03AtanH3_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P03AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH4)) = q11EdgeEndpoint0082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P03AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P03AtanH4 q11EdgeEndpoint0082P03AtanH3 q11EdgeEndpoint0082P03AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P03AtanH2_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P03AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH3)) = q11EdgeEndpoint0082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P03AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P03AtanH3 q11EdgeEndpoint0082P03AtanH2 q11EdgeEndpoint0082P03AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P03AtanH1_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P03AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH2)) = q11EdgeEndpoint0082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P03AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P03AtanH2 q11EdgeEndpoint0082P03AtanH1 q11EdgeEndpoint0082P03AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P03AtanH0_exact : hsum (-q11EdgeEndpoint0082P03AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P03AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P03AtanDown ^ 2)) * q11EdgeEndpoint0082P03AtanH1)) = q11EdgeEndpoint0082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P03AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P03AtanH1 q11EdgeEndpoint0082P03AtanH0 q11EdgeEndpoint0082P03AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P03AtanP0_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P03AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P03AtanP1_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P03AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03AtanP0 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03AtanP0 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = q11EdgeEndpoint0082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03AtanDown ^ 2) 0 q11EdgeEndpoint0082P03AtanP0 q11EdgeEndpoint0082P03AtanP1 q11EdgeEndpoint0082P03AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P03AtanP2_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P03AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03AtanP1 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03AtanP1 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = q11EdgeEndpoint0082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03AtanDown ^ 2) 1 q11EdgeEndpoint0082P03AtanP1 q11EdgeEndpoint0082P03AtanP2 q11EdgeEndpoint0082P03AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P03AtanP3_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P03AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03AtanP2 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03AtanP2 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = q11EdgeEndpoint0082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03AtanDown ^ 2) 2 q11EdgeEndpoint0082P03AtanP2 q11EdgeEndpoint0082P03AtanP3 q11EdgeEndpoint0082P03AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P03AtanP4_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P03AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03AtanP3 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03AtanP3 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = q11EdgeEndpoint0082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03AtanDown ^ 2) 3 q11EdgeEndpoint0082P03AtanP3 q11EdgeEndpoint0082P03AtanP4 q11EdgeEndpoint0082P03AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P03AtanP5_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P03AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03AtanP4 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03AtanP4 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = q11EdgeEndpoint0082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03AtanDown ^ 2) 4 q11EdgeEndpoint0082P03AtanP4 q11EdgeEndpoint0082P03AtanP5 q11EdgeEndpoint0082P03AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P03AtanP6_exact : (q11EdgeEndpoint0082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P03AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanDown) := pow_two q11EdgeEndpoint0082P03AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P03AtanP5 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P03AtanP5 * (q11EdgeEndpoint0082P03AtanDown ^ 2)) = q11EdgeEndpoint0082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P03AtanDown ^ 2) 5 q11EdgeEndpoint0082P03AtanP5 q11EdgeEndpoint0082P03AtanP6 q11EdgeEndpoint0082P03AtanP5_exact hBridge19
def q11EdgeEndpoint0082P03AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P03AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P03AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P03AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P03AtanSeries_exact : atser q11EdgeEndpoint0082P03AtanRatio = q11EdgeEndpoint0082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P03AtanRatio q11EdgeEndpoint0082P03AtanDown q11EdgeEndpoint0082P03AtanUp q11EdgeEndpoint0082P03AtanH0 q11EdgeEndpoint0082P03AtanP6 q11EdgeEndpoint0082P03AtanSeries
    q11EdgeEndpoint0082P03AtanDown_exact q11EdgeEndpoint0082P03AtanUp_exact q11EdgeEndpoint0082P03AtanH0_exact q11EdgeEndpoint0082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanH0) - ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanH0) + ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P03AtanUp - q11EdgeEndpoint0082P03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanH0) + ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P03AtanUp - q11EdgeEndpoint0082P03AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanH0) - ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanH0) + ((q11EdgeEndpoint0082P03AtanDown * q11EdgeEndpoint0082P03AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P03AtanUp - q11EdgeEndpoint0082P03AtanDown)) = q11EdgeEndpoint0082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P03AtanShifted_exact : atanS q11EdgeEndpoint0082P03AtanReduced = q11EdgeEndpoint0082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P03AtanReduced q11EdgeEndpoint0082P03AtanRatio q11EdgeEndpoint0082P03AtanIndex q11EdgeEndpoint0082P03AtanSeries q11EdgeEndpoint0082P03AtanShifted
    q11EdgeEndpoint0082P03AtanIndex_exact q11EdgeEndpoint0082P03AtanRatio_exact q11EdgeEndpoint0082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P03AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P03AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P03AtanSeries.lo) = q11EdgeEndpoint0082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P03AtanSeries.hi) = q11EdgeEndpoint0082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P03AtanPositive_exact : atanP q11EdgeEndpoint0082P03AtanMagnitude = q11EdgeEndpoint0082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P03AtanMagnitude q11EdgeEndpoint0082P03AtanReduced q11EdgeEndpoint0082P03AtanShifted q11EdgeEndpoint0082P03AtanPositive
    q11EdgeEndpoint0082P03AtanReduced_exact q11EdgeEndpoint0082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P03AtanShifted.lo = q11EdgeEndpoint0082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P03AtanShifted.hi = q11EdgeEndpoint0082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P03AtanValue_exact : atanI q11EdgeEndpoint0082P03AtanArgument = q11EdgeEndpoint0082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P03AtanArgument q11EdgeEndpoint0082P03AtanMagnitude q11EdgeEndpoint0082P03AtanPositive q11EdgeEndpoint0082P03AtanValue
    q11EdgeEndpoint0082P03AtanMagnitude_exact q11EdgeEndpoint0082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P03AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P03AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P03AtanPositive.lo) = q11EdgeEndpoint0082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P03AtanPositive.hi) = q11EdgeEndpoint0082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P03 : EV := ⟨⟨((-827734786081 : Rat) / 1099511627776), ((-827734786075 : Rat) / 1099511627776)⟩, ⟨((634857543303 : Rat) / 1099511627776), ((1269715086611 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P03AtU_exact : edge q11EdgeEndpoint0082P03U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P03 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P03U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P03LogArgument q11EdgeEndpoint0082P03AtanArgument q11EdgeEndpoint0082P03LogValue q11EdgeEndpoint0082P03AtanValue q11EdgeEndpoint0082P03
    q11EdgeEndpoint0082P03LogArgument_exact q11EdgeEndpoint0082P03AtanArgument_exact q11EdgeEndpoint0082P03LogValue_exact q11EdgeEndpoint0082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P03U = N3.frac (8907) (5000) := by simp only [q11EdgeEndpoint0082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5000 ≤ (8907 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P03LogValue.lo = N3.frac (634857543303) (549755813888) := by simp only [q11EdgeEndpoint0082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P03LogValue.hi = N3.frac (1269715086611) (1099511627776) := by simp only [q11EdgeEndpoint0082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (634857543303 : Int) * (1099511627776 : Int) = (634857543303 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) = N3.frac (634857543303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1269715086611 : Int) * (2199023255552 : Int) = (1269715086611 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) = N3.frac (1269715086611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((634857543303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464654084473 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464654084473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8907 : Int) * (-464654084473 : Int) * (5497558138880000 : Int) = (-4138673930401011 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) - (1 : Rat))) = N3.frac (-4138673930401011) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4138673930401011 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (-4138673930401011 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.lo)) = N3.frac (-4138673930401011) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1269715086611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929308168941 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929308168941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8907 : Int) * (-929308168941 : Int) * (10995116277760000 : Int) = (-8277347860757487 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) - (1 : Rat))) = N3.frac (-8277347860757487) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-8277347860757487 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (-8277347860757487 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.hi)) = N3.frac (-8277347860757487) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt79 : (-827734786081 : Int) * 5497558138880000 ≤ (-4138673930401011 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4138673930401011 : Int) * 1099511627776 < ((-827734786081 : Int)+1) * 5497558138880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.lo))) = N3.frac (-827734786081) 1099511627776 := root129_rdn_cert (-827734786081 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((-827734786075 : Int)-1) * 10995116277760000 < (-8277347860757487 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-8277347860757487 : Int) * 1099511627776 ≤ (-827734786075 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.hi))) = N3.frac (-827734786075) 1099511627776 := root129_rup_cert (-827734786075 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P03.g.lo = N3.frac (-827734786081) (1099511627776) := by simp only [q11EdgeEndpoint0082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-827734786081 : Int) * 1099511627776 = (-827734786081 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.lo))) = q11EdgeEndpoint0082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P03.g.hi = N3.frac (-827734786075) (1099511627776) := by simp only [q11EdgeEndpoint0082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-827734786075 : Int) * 1099511627776 = (-827734786075 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P03AtanValue.hi))) = q11EdgeEndpoint0082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P03.l.lo = N3.frac (634857543303) (1099511627776) := by simp only [q11EdgeEndpoint0082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (634857543303 : Int) * 1099511627776 = (634857543303 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.lo) = q11EdgeEndpoint0082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P03.l.hi = N3.frac (1269715086611) (2199023255552) := by simp only [q11EdgeEndpoint0082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1269715086611 : Int) * 2199023255552 = (1269715086611 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P03LogValue.hi) = q11EdgeEndpoint0082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P03.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P03AtanValue.lo = q11EdgeEndpoint0082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P03.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P03AtanValue.hi = q11EdgeEndpoint0082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P03_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 3) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P03 := by
  rw [q11EdgeEndpoint0082P03U_exact]
  exact q11EdgeEndpoint0082P03AtU_exact

end Li2Lean.P0.Q11Data
end
