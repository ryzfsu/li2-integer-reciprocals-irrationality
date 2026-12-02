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

def q11EdgeEndpoint0082P05U : Rat := ((7657 : Rat) / 5000)
def q11EdgeEndpoint0082P05LogArgument : Rat := ((58629649 : Rat) / 25000000)
def q11EdgeEndpoint0082P05AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P05U_exact : q11EdgeEndpoint0082X - pinnedEdge 5 = q11EdgeEndpoint0082P05U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 32 - (28 : Int) * 625) * (5000 : Int) = (7657 : Int) * 625 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X - pinnedEdge 5) = N3.frac (7657) (5000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082P05U = N3.frac (7657) (5000) := by simp only [q11EdgeEndpoint0082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7657 : Int) * 5000 = (7657 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X - pinnedEdge 5) = q11EdgeEndpoint0082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082P05LogArgument_exact : q11EdgeEndpoint0082P05U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082P05LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082P05U = N3.frac (7657) (5000) := by simp only [q11EdgeEndpoint0082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7657 : Int) * (7657 : Int) * (25000000 : Int) = (58629649 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05U * q11EdgeEndpoint0082P05U) = N3.frac (58629649) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05U ^ 2) = (q11EdgeEndpoint0082P05U * q11EdgeEndpoint0082P05U) := pow_two q11EdgeEndpoint0082P05U
  have hBridge8 : (q11EdgeEndpoint0082P05U ^ 2) = N3.frac (58629649) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((58629649 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (58629649 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082P05U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (58629649) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082P05LogArgument = N3.frac (58629649) (25000000) := by simp only [q11EdgeEndpoint0082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58629649 : Int) * 25000000 = (58629649 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082P05U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082P05AtanArgument_exact : q11EdgeEndpoint0082P05U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P05AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082P05U = N3.frac (7657) (5000) := by simp only [q11EdgeEndpoint0082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082P05U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082P05U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082P05AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082P05U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082P05AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082P05LogK : Int := 1
def q11EdgeEndpoint0082P05LogDown : Rat := ((644639808079 : Rat) / 549755813888)
def q11EdgeEndpoint0082P05LogUp : Rat := ((1289279616159 : Rat) / 1099511627776)
def q11EdgeEndpoint0082P05LogY : Rat := ((94883994191 : Rat) / 1194395621967)
theorem q11EdgeEndpoint0082P05LogK_exact : logRed q11EdgeEndpoint0082P05LogArgument = q11EdgeEndpoint0082P05LogK := by
  have hBridge1 : q11EdgeEndpoint0082P05LogArgument = N3.frac (58629649) (25000000) := by simp only [q11EdgeEndpoint0082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6372849 : Int) * 58629649 + (-14945516 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082P05LogArgument.num = (58629649 : Int) ∧ q11EdgeEndpoint0082P05LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (6372849) (-14945516) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 25 ≤ 58629649 := by decide +kernel
  have hInt6 : (58629649 : Nat) < 2 ^ (25 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 58629649 = 25 := N3.log2 hInt5 hInt6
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
  have hInt21 : (58629649 : Int) * 1 * (50000000 : Int) = (58629649 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P05LogArgument / pow2z (1 : Int)) = N3.frac (58629649) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (58629649 : Int) * 3 ≤ (4 : Int) * 50000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (50000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 50000000 ≤ (58629649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (25 : Int) - 24 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 58629649 : Int) - (Nat.log2 25000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082P05LogDown_exact : rdn (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK) = q11EdgeEndpoint0082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P05LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogArgument = N3.frac (58629649) (25000000) := by simp only [q11EdgeEndpoint0082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58629649 : Int) * 1 * (50000000 : Int) = (58629649 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK) = N3.frac (58629649) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : (1289279616158 : Int) * 50000000 ≤ (58629649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (58629649 : Int) * 1099511627776 < ((1289279616158 : Int)+1) * 50000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK)) = N3.frac (1289279616158) 1099511627776 := root129_rdn_cert (1289279616158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P05LogDown = N3.frac (644639808079) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1289279616158 : Int) * 549755813888 = (644639808079 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK)) = q11EdgeEndpoint0082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P05LogUp_exact : rup (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK) = q11EdgeEndpoint0082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeEndpoint0082P05LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogArgument = N3.frac (58629649) (25000000) := by simp only [q11EdgeEndpoint0082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58629649 : Int) * 1 * (50000000 : Int) = (58629649 : Int) * 25000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK) = N3.frac (58629649) (50000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000000 : Nat) := by decide +kernel
  have hInt17 : ((1289279616159 : Int)-1) * 50000000 < (58629649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (58629649 : Int) * 1099511627776 ≤ (1289279616159 : Int) * 50000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK)) = N3.frac (1289279616159) 1099511627776 := root129_rup_cert (1289279616159 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082P05LogUp = N3.frac (1289279616159) (1099511627776) := by simp only [q11EdgeEndpoint0082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1289279616159 : Int) * 1099511627776 = (1289279616159 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082P05LogArgument / pow2z q11EdgeEndpoint0082P05LogK)) = q11EdgeEndpoint0082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082P05LogY_exact : logCoordinate q11EdgeEndpoint0082P05LogDown = q11EdgeEndpoint0082P05LogY := by
  have hBridge1 : q11EdgeEndpoint0082P05LogDown = N3.frac (644639808079) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((644639808079 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94883994191 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082P05LogDown - (1 : Rat)) = N3.frac (94883994191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((644639808079 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194395621967 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082P05LogDown + (1 : Rat)) = N3.frac (1194395621967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94883994191 : Int) * 549755813888 * (1194395621967 : Int) = (94883994191 : Int) * 549755813888 * (1194395621967 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082P05LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P05LogDown + (1 : Rat))) = N3.frac (94883994191) (1194395621967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082P05LogDown = ((q11EdgeEndpoint0082P05LogDown - (1 : Rat)) / (q11EdgeEndpoint0082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082P05LogDown = N3.frac (94883994191) (1194395621967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94883994191 : Int) * 1194395621967 = (94883994191 : Int) * 1194395621967 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082P05LogDown = q11EdgeEndpoint0082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082P05LogH0 : Rat := ((325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004 : Rat) / 324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695)
def q11EdgeEndpoint0082P05LogH1 : Rat := ((76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589 : Rat) / 227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255)
def q11EdgeEndpoint0082P05LogH2 : Rat := ((32080772444565938080770370403151115592220809157134012807673183688425985184 : Rat) / 159680508308239106381710181998386544183330630988451096006014753338013558295)
def q11EdgeEndpoint0082P05LogH3 : Rat := ((22496914144529835463994204984501208465475482838135 : Rat) / 156705246336572675229215863059634535895468316603917)
def q11EdgeEndpoint0082P05LogH4 : Rat := ((1752601852299560444237812 : Rat) / 15692389919513304502439979)
def q11EdgeEndpoint0082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P05LogP1 : Rat := ((9002972353637721744481 : Rat) / 1426580901773936772949089)
def q11EdgeEndpoint0082P05LogP2 : Rat := ((81053511200365139078345435690969889853959361 : Rat) / 2035133069306138639340465754021227738902185929921)
def q11EdgeEndpoint0082P05LogP3 : Rat := ((729722520502152777186350987326762005890620652445057819021800036641 : Rat) / 2903281969240711025122003309061573530606011472517292654654813697054791969)
def q11EdgeEndpoint0082P05LogP4 : Rat := ((6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321 : Rat) / 4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241)
def q11EdgeEndpoint0082P05LogP5 : Rat := ((59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401 : Rat) / 5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449)
def q11EdgeEndpoint0082P05LogP6 : Rat := ((532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881 : Rat) / 8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961)
theorem q11EdgeEndpoint0082P05LogH6_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 6 0 = q11EdgeEndpoint0082P05LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082P05LogH5_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 5 1 = q11EdgeEndpoint0082P05LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9002972353637721744481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1426580901773936772949089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH6)) = q11EdgeEndpoint0082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 5 0 q11EdgeEndpoint0082P05LogH6 q11EdgeEndpoint0082P05LogH5 q11EdgeEndpoint0082P05LogH6_exact hBridge32
theorem q11EdgeEndpoint0082P05LogH4_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 4 2 = q11EdgeEndpoint0082P05LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH4 = N3.frac (1752601852299560444237812) (15692389919513304502439979) := by simp only [q11EdgeEndpoint0082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15692389919513304502439979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9002972353637721744481 : Int) * (1 : Int) * (15692389919513304502439979 : Int) = (9002972353637721744481 : Int) * 1426580901773936772949089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH5) = N3.frac (9002972353637721744481) (15692389919513304502439979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15692389919513304502439979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15692389919513304502439979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15692389919513304502439979 + (9002972353637721744481 : Int) * 9) * (15692389919513304502439979 : Int) = (1752601852299560444237812 : Int) * 9 * 15692389919513304502439979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH5)) = N3.frac (1752601852299560444237812) (15692389919513304502439979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15692389919513304502439979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15692389919513304502439979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1752601852299560444237812 : Int) * 15692389919513304502439979 = (1752601852299560444237812 : Int) * 15692389919513304502439979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH5)) = q11EdgeEndpoint0082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 4 1 q11EdgeEndpoint0082P05LogH5 q11EdgeEndpoint0082P05LogH4 q11EdgeEndpoint0082P05LogH5_exact hBridge32
theorem q11EdgeEndpoint0082P05LogH3_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 3 3 = q11EdgeEndpoint0082P05LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH3 = N3.frac (22496914144529835463994204984501208465475482838135) (156705246336572675229215863059634535895468316603917) := by simp only [q11EdgeEndpoint0082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P05LogH4 = N3.frac (1752601852299560444237812) (15692389919513304502439979) := by simp only [q11EdgeEndpoint0082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15692389919513304502439979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22386463762367525032745123294233505127924045229131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9002972353637721744481 : Int) * (1752601852299560444237812 : Int) * (22386463762367525032745123294233505127924045229131 : Int) = (15778626023187204464154527181100476793062515572 : Int) * 1426580901773936772949089 * 15692389919513304502439979 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH4) = N3.frac (15778626023187204464154527181100476793062515572) (22386463762367525032745123294233505127924045229131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22386463762367525032745123294233505127924045229131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (156705246336572675229215863059634535895468316603917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22386463762367525032745123294233505127924045229131 + (15778626023187204464154527181100476793062515572 : Int) * 7) * (156705246336572675229215863059634535895468316603917 : Int) = (22496914144529835463994204984501208465475482838135 : Int) * 7 * 22386463762367525032745123294233505127924045229131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH4)) = N3.frac (22496914144529835463994204984501208465475482838135) (156705246336572675229215863059634535895468316603917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156705246336572675229215863059634535895468316603917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (156705246336572675229215863059634535895468316603917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22496914144529835463994204984501208465475482838135 : Int) * 156705246336572675229215863059634535895468316603917 = (22496914144529835463994204984501208465475482838135 : Int) * 156705246336572675229215863059634535895468316603917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH4)) = q11EdgeEndpoint0082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 3 2 q11EdgeEndpoint0082P05LogH4 q11EdgeEndpoint0082P05LogH3 q11EdgeEndpoint0082P05LogH4_exact hBridge32
theorem q11EdgeEndpoint0082P05LogH2_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 2 4 = q11EdgeEndpoint0082P05LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH2 = N3.frac (32080772444565938080770370403151115592220809157134012807673183688425985184) (159680508308239106381710181998386544183330630988451096006014753338013558295) := by simp only [q11EdgeEndpoint0082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P05LogH3 = N3.frac (22496914144529835463994204984501208465475482838135) (156705246336572675229215863059634535895468316603917) := by simp only [q11EdgeEndpoint0082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (156705246336572675229215863059634535895468316603917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31936101661647821276342036399677308836666126197690219201202950667602711659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9002972353637721744481 : Int) * (22496914144529835463994204984501208465475482838135 : Int) * (31936101661647821276342036399677308836666126197690219201202950667602711659 : Int) = (28934156583623360885666800694761351110936591888758721294046604164654705 : Int) * 1426580901773936772949089 * 156705246336572675229215863059634535895468316603917 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH3) = N3.frac (28934156583623360885666800694761351110936591888758721294046604164654705) (31936101661647821276342036399677308836666126197690219201202950667602711659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31936101661647821276342036399677308836666126197690219201202950667602711659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (159680508308239106381710181998386544183330630988451096006014753338013558295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31936101661647821276342036399677308836666126197690219201202950667602711659 + (28934156583623360885666800694761351110936591888758721294046604164654705 : Int) * 5) * (159680508308239106381710181998386544183330630988451096006014753338013558295 : Int) = (32080772444565938080770370403151115592220809157134012807673183688425985184 : Int) * 5 * 31936101661647821276342036399677308836666126197690219201202950667602711659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH3)) = N3.frac (32080772444565938080770370403151115592220809157134012807673183688425985184) (159680508308239106381710181998386544183330630988451096006014753338013558295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159680508308239106381710181998386544183330630988451096006014753338013558295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159680508308239106381710181998386544183330630988451096006014753338013558295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32080772444565938080770370403151115592220809157134012807673183688425985184 : Int) * 159680508308239106381710181998386544183330630988451096006014753338013558295 = (32080772444565938080770370403151115592220809157134012807673183688425985184 : Int) * 159680508308239106381710181998386544183330630988451096006014753338013558295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH3)) = q11EdgeEndpoint0082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 2 3 q11EdgeEndpoint0082P05LogH3 q11EdgeEndpoint0082P05LogH2 q11EdgeEndpoint0082P05LogH3_exact hBridge32
theorem q11EdgeEndpoint0082P05LogH1_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 1 5 = q11EdgeEndpoint0082P05LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH1 = N3.frac (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589) (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255) := by simp only [q11EdgeEndpoint0082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P05LogH2 = N3.frac (32080772444565938080770370403151115592220809157134012807673183688425985184) (159680508308239106381710181998386544183330630988451096006014753338013558295) := by simp only [q11EdgeEndpoint0082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (159680508308239106381710181998386544183330630988451096006014753338013558295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9002972353637721744481 : Int) * (32080772444565938080770370403151115592220809157134012807673183688425985184 : Int) * (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) = (288822307401769971794332110582840067451745227407899083872066460900398850142645791192591539769504 : Int) * 1426580901773936772949089 * 159680508308239106381710181998386544183330630988451096006014753338013558295 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH2) = N3.frac (288822307401769971794332110582840067451745227407899083872066460900398850142645791192591539769504) (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 + (288822307401769971794332110582840067451745227407899083872066460900398850142645791192591539769504 : Int) * 3) * (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) = (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589 : Int) * 3 * 227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH2)) = N3.frac (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589) (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589 : Int) * 227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 = (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589 : Int) * 227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH2)) = q11EdgeEndpoint0082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 1 4 q11EdgeEndpoint0082P05LogH2 q11EdgeEndpoint0082P05LogH1 q11EdgeEndpoint0082P05LogH2_exact hBridge32
theorem q11EdgeEndpoint0082P05LogH0_exact : hsum (q11EdgeEndpoint0082P05LogY ^ 2) 0 6 = q11EdgeEndpoint0082P05LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge8 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082P05LogH0 = N3.frac (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004) (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695) := by simp only [q11EdgeEndpoint0082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082P05LogH1 = N3.frac (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589) (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255) := by simp only [q11EdgeEndpoint0082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9002972353637721744481 : Int) * (76221210153431219107928908878288166760587360851591917991550774458630849711058678532821949462650589 : Int) * (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) = (686217447772152076821268356438039571701414398399697784154651953734284531887803965036250289355112258093254671171242149309 : Int) * 1426580901773936772949089 * 227797163538088347408403730303115980079406846872552056723036123993191352582748098224888073768643255 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH1) = N3.frac (686217447772152076821268356438039571701414398399697784154651953734284531887803965036250289355112258093254671171242149309) (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 + (686217447772152076821268356438039571701414398399697784154651953734284531887803965036250289355112258093254671171242149309 : Int) * 1) * (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) = (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004 : Int) * 1 * 324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH1)) = N3.frac (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004) (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004 : Int) * 324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 = (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004 : Int) * 324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082P05LogY ^ 2) * q11EdgeEndpoint0082P05LogH1)) = q11EdgeEndpoint0082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 0 5 q11EdgeEndpoint0082P05LogH1 q11EdgeEndpoint0082P05LogH0 q11EdgeEndpoint0082P05LogH1_exact hBridge32
theorem q11EdgeEndpoint0082P05LogP0_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P05LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P05LogP1_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P05LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP1 = N3.frac (9002972353637721744481) (1426580901773936772949089) := by simp only [q11EdgeEndpoint0082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge10 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9002972353637721744481 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1 * 1426580901773936772949089 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogP0 * (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9002972353637721744481 : Int) * 1426580901773936772949089 = (9002972353637721744481 : Int) * 1426580901773936772949089 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05LogP0 * (q11EdgeEndpoint0082P05LogY ^ 2)) = q11EdgeEndpoint0082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 0 q11EdgeEndpoint0082P05LogP0 q11EdgeEndpoint0082P05LogP1 q11EdgeEndpoint0082P05LogP0_exact hBridge19
theorem q11EdgeEndpoint0082P05LogP2_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P05LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP2 = N3.frac (81053511200365139078345435690969889853959361) (2035133069306138639340465754021227738902185929921) := by simp only [q11EdgeEndpoint0082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05LogP1 = N3.frac (9002972353637721744481) (1426580901773936772949089) := by simp only [q11EdgeEndpoint0082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge10 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge9.trans hBridge8
  have hInt11 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2035133069306138639340465754021227738902185929921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9002972353637721744481 : Int) * (9002972353637721744481 : Int) * (2035133069306138639340465754021227738902185929921 : Int) = (81053511200365139078345435690969889853959361 : Int) * 1426580901773936772949089 * 1426580901773936772949089 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogP1 * (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (81053511200365139078345435690969889853959361) (2035133069306138639340465754021227738902185929921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2035133069306138639340465754021227738902185929921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2035133069306138639340465754021227738902185929921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81053511200365139078345435690969889853959361 : Int) * 2035133069306138639340465754021227738902185929921 = (81053511200365139078345435690969889853959361 : Int) * 2035133069306138639340465754021227738902185929921 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05LogP1 * (q11EdgeEndpoint0082P05LogY ^ 2)) = q11EdgeEndpoint0082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 1 q11EdgeEndpoint0082P05LogP1 q11EdgeEndpoint0082P05LogP2 q11EdgeEndpoint0082P05LogP1_exact hBridge19
theorem q11EdgeEndpoint0082P05LogP3_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P05LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP3 = N3.frac (729722520502152777186350987326762005890620652445057819021800036641) (2903281969240711025122003309061573530606011472517292654654813697054791969) := by simp only [q11EdgeEndpoint0082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05LogP2 = N3.frac (81053511200365139078345435690969889853959361) (2035133069306138639340465754021227738902185929921) := by simp only [q11EdgeEndpoint0082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge10 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge9.trans hBridge8
  have hInt11 : (2035133069306138639340465754021227738902185929921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2903281969240711025122003309061573530606011472517292654654813697054791969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81053511200365139078345435690969889853959361 : Int) * (9002972353637721744481 : Int) * (2903281969240711025122003309061573530606011472517292654654813697054791969 : Int) = (729722520502152777186350987326762005890620652445057819021800036641 : Int) * 2035133069306138639340465754021227738902185929921 * 1426580901773936772949089 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogP2 * (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (729722520502152777186350987326762005890620652445057819021800036641) (2903281969240711025122003309061573530606011472517292654654813697054791969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2903281969240711025122003309061573530606011472517292654654813697054791969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2903281969240711025122003309061573530606011472517292654654813697054791969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (729722520502152777186350987326762005890620652445057819021800036641 : Int) * 2903281969240711025122003309061573530606011472517292654654813697054791969 = (729722520502152777186350987326762005890620652445057819021800036641 : Int) * 2903281969240711025122003309061573530606011472517292654654813697054791969 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05LogP2 * (q11EdgeEndpoint0082P05LogY ^ 2)) = q11EdgeEndpoint0082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 2 q11EdgeEndpoint0082P05LogP2 q11EdgeEndpoint0082P05LogP3 q11EdgeEndpoint0082P05LogP2_exact hBridge19
theorem q11EdgeEndpoint0082P05LogP4_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P05LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP4 = N3.frac (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321) (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241) := by simp only [q11EdgeEndpoint0082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05LogP3 = N3.frac (729722520502152777186350987326762005890620652445057819021800036641) (2903281969240711025122003309061573530606011472517292654654813697054791969) := by simp only [q11EdgeEndpoint0082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge10 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge9.trans hBridge8
  have hInt11 : (2903281969240711025122003309061573530606011472517292654654813697054791969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (729722520502152777186350987326762005890620652445057819021800036641 : Int) * (9002972353637721744481 : Int) * (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 : Int) = (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321 : Int) * 2903281969240711025122003309061573530606011472517292654654813697054791969 * 1426580901773936772949089 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogP3 * (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321) (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321 : Int) * 4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 = (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321 : Int) * 4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05LogP3 * (q11EdgeEndpoint0082P05LogY ^ 2)) = q11EdgeEndpoint0082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 3 q11EdgeEndpoint0082P05LogP3 q11EdgeEndpoint0082P05LogP4 q11EdgeEndpoint0082P05LogP3_exact hBridge19
theorem q11EdgeEndpoint0082P05LogP5_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P05LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP5 = N3.frac (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401) (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449) := by simp only [q11EdgeEndpoint0082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05LogP4 = N3.frac (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321) (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241) := by simp only [q11EdgeEndpoint0082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge10 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge9.trans hBridge8
  have hInt11 : (4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6569671677907717048752592225040350366504860265147354796692811904526801490608448239528321 : Int) * (9002972353637721744481 : Int) * (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 : Int) = (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401 : Int) * 4141766609783424498334613278238472365080124488591855576782474981694388228777238149543419523066241 * 1426580901773936772949089 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogP4 * (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401) (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401 : Int) * 5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 = (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401 : Int) * 5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05LogP4 * (q11EdgeEndpoint0082P05LogY ^ 2)) = q11EdgeEndpoint0082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 4 q11EdgeEndpoint0082P05LogP4 q11EdgeEndpoint0082P05LogP5 q11EdgeEndpoint0082P05LogP4_exact hBridge19
theorem q11EdgeEndpoint0082P05LogP6_exact : (q11EdgeEndpoint0082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P05LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082P05LogP6 = N3.frac (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881) (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961) := by simp only [q11EdgeEndpoint0082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05LogP5 = N3.frac (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401) (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449) := by simp only [q11EdgeEndpoint0082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge10 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge9.trans hBridge8
  have hInt11 : (5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59146572488679919958369068603583676697800243773592811904762232715753652464695084516115006472937707208724946401 : Int) * (9002972353637721744481 : Int) * (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 : Int) = (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881 : Int) * 5908565145122018619983737915215554149567725860198924116548679641733921317069042841863222592031675926098821593441467604449 * 1426580901773936772949089 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05LogP5 * (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881) (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881 : Int) * 8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 = (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881 : Int) * 8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05LogP5 * (q11EdgeEndpoint0082P05LogY ^ 2)) = q11EdgeEndpoint0082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05LogY ^ 2) 5 q11EdgeEndpoint0082P05LogP5 q11EdgeEndpoint0082P05LogP6 q11EdgeEndpoint0082P05LogP5_exact hBridge19
def q11EdgeEndpoint0082P05LogPositive : QI := ⟨((117148112261 : Rat) / 137438953472), ((468592449045 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P05LogPositive_exact : logPos q11EdgeEndpoint0082P05LogArgument q11EdgeEndpoint0082P05LogK = q11EdgeEndpoint0082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082P05LogArgument q11EdgeEndpoint0082P05LogK q11EdgeEndpoint0082P05LogDown q11EdgeEndpoint0082P05LogUp q11EdgeEndpoint0082P05LogY q11EdgeEndpoint0082P05LogH0 q11EdgeEndpoint0082P05LogP6 q11EdgeEndpoint0082P05LogPositive
    q11EdgeEndpoint0082P05LogDown_exact q11EdgeEndpoint0082P05LogUp_exact q11EdgeEndpoint0082P05LogY_exact q11EdgeEndpoint0082P05LogH0_exact q11EdgeEndpoint0082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05LogDown = N3.frac (644639808079) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P05LogUp = N3.frac (1289279616159) (1099511627776) := by simp only [q11EdgeEndpoint0082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P05LogY = N3.frac (94883994191) (1194395621967) := by simp only [q11EdgeEndpoint0082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P05LogH0 = N3.frac (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004) (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695) := by simp only [q11EdgeEndpoint0082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082P05LogP6 = N3.frac (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881) (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961) := by simp only [q11EdgeEndpoint0082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (644639808079 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1194395621967 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1194395621967 ≤ (94883994191 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpoint0082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94883994191 : Int) * (325657300429483176175926853693293517797926336709340524194332032249099956970685160267513492851097288193528442310451960394004 : Int) * (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) = (30899665402207823493408873179875369038396397644174976353095895503048824982184840704112654261697635120930605603978202428609237607230764 : Int) * 1194395621967 * 324971082981711024099105585336855478226224922310940826410177380295365672438797356302477242561742175935435187639280718244695 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0) = N3.frac (30899665402207823493408873179875369038396397644174976353095895503048824982184840704112654261697635120930605603978202428609237607230764) (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (30899665402207823493408873179875369038396397644174976353095895503048824982184840704112654261697635120930605603978202428609237607230764 : Int) * (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) = (61799330804415646986817746359750738076792795288349952706191791006097649964369681408225308523395270241861211207956404857218475214461528 : Int) * 1 * 388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) = N3.frac (61799330804415646986817746359750738076792795288349952706191791006097649964369681408225308523395270241861211207956404857218475214461528) (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10067615870179131945328511078762247904223648937090002654386967716200393299457382849469630734321451482759378145890045720688934382595149414673452893729897142287 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94883994191 : Int) * (532494956928014780239002515789110729357894479562293557972666316587349316177435063934014540805636814376103934387602333555548942562881 : Int) * (10067615870179131945328511078762247904223648937090002654386967716200393299457382849469630734321451482759378145890045720688934382595149414673452893729897142287 : Int) = (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * 1194395621967 * 8429046192918220919010378262328887192522296615085247225299006391230108268404199176080845771161173423329658578453768355974356324576600945866896961 := by decide +kernel
  have hBridge31 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) = N3.frac (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271) (10067615870179131945328511078762247904223648937090002654386967716200393299457382849469630734321451482759378145890045720688934382595149414673452893729897142287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1194395621967 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (94883994191 : Int) * (94883994191 : Int) * (1426580901773936772949089 : Int) = (9002972353637721744481 : Int) * 1194395621967 * 1194395621967 := by decide +kernel
  have hBridge36 : (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) = N3.frac (9002972353637721744481) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpoint0082P05LogY ^ 2) = (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogY) := pow_two q11EdgeEndpoint0082P05LogY
  have hBridge38 : (q11EdgeEndpoint0082P05LogY ^ 2) = N3.frac (9002972353637721744481) (1426580901773936772949089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1426580901773936772949089 - (9002972353637721744481 : Int) * 1) * (1426580901773936772949089 : Int) = (1417577929420299051204608 : Int) * 1 * 1426580901773936772949089 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2)) = N3.frac (1417577929420299051204608) (1426580901773936772949089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10067615870179131945328511078762247904223648937090002654386967716200393299457382849469630734321451482759378145890045720688934382595149414673452893729897142287 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1426580901773936772949089 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (10004080414718064704915877813046812875613221361282966708130770045571193407158167323643086325072525891506361445587171641936077148225984619296845387532823691264 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1417577929420299051204608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * 1426580901773936772949089 * (10004080414718064704915877813046812875613221361282966708130770045571193407158167323643086325072525891506361445587171641936077148225984619296845387532823691264 : Int) = (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * 10067615870179131945328511078762247904223648937090002654386967716200393299457382849469630734321451482759378145890045720688934382595149414673452893729897142287 * (1417577929420299051204608 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))) = N3.frac (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271) (10004080414718064704915877813046812875613221361282966708130770045571193407158167323643086325072525891506361445587171641936077148225984619296845387532823691264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (10004080414718064704915877813046812875613221361282966708130770045571193407158167323643086325072525891506361445587171641936077148225984619296845387532823691264 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * (5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 : Int) = (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * 1 * 10004080414718064704915877813046812875613221361282966708130770045571193407158167323643086325072525891506361445587171641936077148225984619296845387532823691264 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2)))) = N3.frac (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271) (5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeEndpoint0082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeEndpoint0082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeEndpoint0082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpoint0082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1289279616159 : Int) * 549755813888 - (644639808079 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeEndpoint0082P05LogUp - q11EdgeEndpoint0082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1289279616158 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (644639808079 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1289279616158 : Int) = (1 : Int) * 1099511627776 * (644639808079 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpoint0082P05LogUp - q11EdgeEndpoint0082P05LogDown) / q11EdgeEndpoint0082P05LogDown) = N3.frac (1) (1289279616158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (91704070468248926461728879952929118026454529145093861491198725417735939565616533800061624646498154005474979917882406717747373858738192343554416052384217169920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((61799330804415646986817746359750738076792795288349952706191791006097649964369681408225308523395270241861211207956404857218475214461528 : Int) * 5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 - (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * 388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065) * (91704070468248926461728879952929118026454529145093861491198725417735939565616533800061624646498154005474979917882406717747373858738192343554416052384217169920 : Int) = (14600894566879679872603300549997609280094857407312790043102169258095204507373763355408599310356238725928278320524835123138787517201153021203309447635047941869 : Int) * 388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 * 5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) = N3.frac (14600894566879679872603300549997609280094857407312790043102169258095204507373763355408599310356238725928278320524835123138787517201153021203309447635047941869) (91704070468248926461728879952929118026454529145093861491198725417735939565616533800061624646498154005474979917882406717747373858738192343554416052384217169920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpoint0082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (91704070468248926461728879952929118026454529145093861491198725417735939565616533800061624646498154005474979917882406717747373858738192343554416052384217169920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (8745581671547787328884971614163314631123974718579660557861206571363061863481191043859636749887290382907388679302445098662125955461329683642808537710592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((14600894566879679872603300549997609280094857407312790043102169258095204507373763355408599310356238725928278320524835123138787517201153021203309447635047941869 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 91704070468248926461728879952929118026454529145093861491198725417735939565616533800061624646498154005474979917882406717747373858738192343554416052384217169920) * (8745581671547787328884971614163314631123974718579660557861206571363061863481191043859636749887290382907388679302445098662125955461329683642808537710592000000000000000000000 : Int) = (7454425092488953294822699433872205436136886889577331989733484970206242020435472677227626881918094279897698145034471745808502306058973507214162680806993313954893206537072989 : Int) * 91704070468248926461728879952929118026454529145093861491198725417735939565616533800061624646498154005474979917882406717747373858738192343554416052384217169920 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogK : Rat) * L2.lo)) = N3.frac (7454425092488953294822699433872205436136886889577331989733484970206242020435472677227626881918094279897698145034471745808502306058973507214162680806993313954893206537072989) (8745581671547787328884971614163314631123974718579660557861206571363061863481191043859636749887290382907388679302445098662125955461329683642808537710592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((61799330804415646986817746359750738076792795288349952706191791006097649964369681408225308523395270241861211207956404857218475214461528 : Int) * 5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 + (50525248399894549613359656299768368225450232958779630177315192519855419460267570931594749297111575955317990999645504959502750241952593456224271 : Int) * 388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065) * (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 : Int) = (43802683700644597395133890050450297402477546742443169654931973533605118193298474162366427363871191600207517234929590348426323557149004366136543128185328495417 : Int) * 388144038779230307514711741446817094124003142014012423329116791996677972500238558122372613512395170625500050975236043908382969023215065 * 5002040207359032352457938906523406437806610680641483354065385022785596703579083661821543162536262945753180722793585820968038574112992309648422693766411845632 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) = N3.frac (43802683700644597395133890050450297402477546742443169654931973533605118193298474162366427363871191600207517234929590348426323557149004366136543128185328495417) (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1289279616158 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((43802683700644597395133890050450297402477546742443169654931973533605118193298474162366427363871191600207517234929590348426323557149004366136543128185328495417 : Int) * 1289279616158 + (1 : Int) * 275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760) * (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 : Int) = (43802683700857981837078741242108244278430351496690382104666556180892959993770815465730537694665916149450625708333092758997199936600770749777898618610866318137 : Int) * 275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 * 1289279616158 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogUp - q11EdgeEndpoint0082P05LogDown) / q11EdgeEndpoint0082P05LogDown)) = N3.frac (43802683700857981837078741242108244278430351496690382104666556180892959993770815465730537694665916149450625708333092758997199936600770749777898618610866318137) (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpoint0082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (26236745014643361986654914842489943893371924155738981673583619714089185590443573131578910249661871148722166037907335295986377866383989050928425613131776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((43802683700857981837078741242108244278430351496690382104666556180892959993770815465730537694665916149450625708333092758997199936600770749777898618610866318137 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760) * (26236745014643361986654914842489943893371924155738981673583619714089185590443573131578910249661871148722166037907335295986377866383989050928425613131776000000000000000000000 : Int) = (22363275277487739841623702836101495155297387612187768305153157623063282112190962554517462743980262603970168831303412362249769758901003364118494778917136354901089307431381993 : Int) * 275112211404746779385186639858787354079363587435281584473596176253207818696849601400184873939494462016424939753647220153242121576214577030663248157152651509760 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogUp - q11EdgeEndpoint0082P05LogDown) / q11EdgeEndpoint0082P05LogDown)) + ((q11EdgeEndpoint0082P05LogK : Rat) * L2.hi)) = N3.frac (22363275277487739841623702836101495155297387612187768305153157623063282112190962554517462743980262603970168831303412362249769758901003364118494778917136354901089307431381993) (26236745014643361986654914842489943893371924155738981673583619714089185590443573131578910249661871148722166037907335295986377866383989050928425613131776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8745581671547787328884971614163314631123974718579660557861206571363061863481191043859636749887290382907388679302445098662125955461329683642808537710592000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (937184898088 : Int) * 8745581671547787328884971614163314631123974718579660557861206571363061863481191043859636749887290382907388679302445098662125955461329683642808537710592000000000000000000000 ≤ (7454425092488953294822699433872205436136886889577331989733484970206242020435472677227626881918094279897698145034471745808502306058973507214162680806993313954893206537072989 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (7454425092488953294822699433872205436136886889577331989733484970206242020435472677227626881918094279897698145034471745808502306058973507214162680806993313954893206537072989 : Int) * 1099511627776 < ((937184898088 : Int)+1) * 8745581671547787328884971614163314631123974718579660557861206571363061863481191043859636749887290382907388679302445098662125955461329683642808537710592000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogK : Rat) * L2.lo))) = N3.frac (937184898088) 1099511627776 := root129_rdn_cert (937184898088 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (26236745014643361986654914842489943893371924155738981673583619714089185590443573131578910249661871148722166037907335295986377866383989050928425613131776000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((937184898090 : Int)-1) * 26236745014643361986654914842489943893371924155738981673583619714089185590443573131578910249661871148722166037907335295986377866383989050928425613131776000000000000000000000 < (22363275277487739841623702836101495155297387612187768305153157623063282112190962554517462743980262603970168831303412362249769758901003364118494778917136354901089307431381993 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (22363275277487739841623702836101495155297387612187768305153157623063282112190962554517462743980262603970168831303412362249769758901003364118494778917136354901089307431381993 : Int) * 1099511627776 ≤ (937184898090 : Int) * 26236745014643361986654914842489943893371924155738981673583619714089185590443573131578910249661871148722166037907335295986377866383989050928425613131776000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogUp - q11EdgeEndpoint0082P05LogDown) / q11EdgeEndpoint0082P05LogDown)) + ((q11EdgeEndpoint0082P05LogK : Rat) * L2.hi))) = N3.frac (937184898090) 1099511627776 := root129_rup_cert (937184898090 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpoint0082P05LogPositive.lo = N3.frac (117148112261) (137438953472) := by simp only [q11EdgeEndpoint0082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpoint0082P05LogPositive.hi = N3.frac (468592449045) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (937184898088 : Int) * 137438953472 = (117148112261 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (937184898090 : Int) * 549755813888 = (468592449045 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082P05LogY * q11EdgeEndpoint0082P05LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082P05LogY ^ 2))))) + ((q11EdgeEndpoint0082P05LogUp - q11EdgeEndpoint0082P05LogDown) / q11EdgeEndpoint0082P05LogDown)) + ((q11EdgeEndpoint0082P05LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpoint0082P05LogValue : QI := ⟨((117148112261 : Rat) / 137438953472), ((468592449045 : Rat) / 549755813888)⟩
theorem q11EdgeEndpoint0082P05LogValue_exact : logI q11EdgeEndpoint0082P05LogArgument = q11EdgeEndpoint0082P05LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082P05LogArgument q11EdgeEndpoint0082P05LogK q11EdgeEndpoint0082P05LogPositive q11EdgeEndpoint0082P05LogValue q11EdgeEndpoint0082P05LogK_exact q11EdgeEndpoint0082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05LogArgument = N3.frac (58629649) (25000000) := by simp only [q11EdgeEndpoint0082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (58629649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P05LogPositive.lo = N3.frac (117148112261) (137438953472) := by simp only [q11EdgeEndpoint0082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P05LogPositive.hi = N3.frac (468592449045) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P05LogValue.lo = N3.frac (117148112261) (137438953472) := by simp only [q11EdgeEndpoint0082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P05LogValue.hi = N3.frac (468592449045) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (117148112261 : Int) * 137438953472 = (117148112261 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P05LogPositive.lo = q11EdgeEndpoint0082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (468592449045 : Int) * 549755813888 = (468592449045 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P05LogPositive.hi = q11EdgeEndpoint0082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082P05AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082P05AtanArgument = q11EdgeEndpoint0082P05AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P05AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P05AtanArgument = q11EdgeEndpoint0082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P05AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082P05AtanMagnitude = q11EdgeEndpoint0082P05AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082P05AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082P05AtanMagnitude = q11EdgeEndpoint0082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082P05AtanIndex_exact : atIdx q11EdgeEndpoint0082P05AtanReduced = q11EdgeEndpoint0082P05AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082P05AtanIndex]
theorem q11EdgeEndpoint0082P05AtanRatio_exact : (q11EdgeEndpoint0082P05AtanReduced - (q11EdgeEndpoint0082P05AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082P05AtanReduced * ((q11EdgeEndpoint0082P05AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082P05AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P05AtanReduced - ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082P05AtanReduced * ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082P05AtanReduced * ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P05AtanReduced - ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P05AtanReduced * ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082P05AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P05AtanReduced - ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082P05AtanReduced * ((q11EdgeEndpoint0082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082P05AtanDown_exact : rdn q11EdgeEndpoint0082P05AtanRatio = q11EdgeEndpoint0082P05AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082P05AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082P05AtanRatio) = q11EdgeEndpoint0082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082P05AtanUp_exact : rup q11EdgeEndpoint0082P05AtanRatio = q11EdgeEndpoint0082P05AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082P05AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082P05AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082P05AtanRatio) = q11EdgeEndpoint0082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082P05AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082P05AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082P05AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082P05AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082P05AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082P05AtanH6_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082P05AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082P05AtanH5_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082P05AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH6)) = q11EdgeEndpoint0082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P05AtanDown ^ 2) 5 0 q11EdgeEndpoint0082P05AtanH6 q11EdgeEndpoint0082P05AtanH5 q11EdgeEndpoint0082P05AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082P05AtanH4_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082P05AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH5)) = q11EdgeEndpoint0082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P05AtanDown ^ 2) 4 1 q11EdgeEndpoint0082P05AtanH5 q11EdgeEndpoint0082P05AtanH4 q11EdgeEndpoint0082P05AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082P05AtanH3_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082P05AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P05AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH4)) = q11EdgeEndpoint0082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P05AtanDown ^ 2) 3 2 q11EdgeEndpoint0082P05AtanH4 q11EdgeEndpoint0082P05AtanH3 q11EdgeEndpoint0082P05AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082P05AtanH2_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082P05AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P05AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH3)) = q11EdgeEndpoint0082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P05AtanDown ^ 2) 2 3 q11EdgeEndpoint0082P05AtanH3 q11EdgeEndpoint0082P05AtanH2 q11EdgeEndpoint0082P05AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082P05AtanH1_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082P05AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P05AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH2)) = q11EdgeEndpoint0082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P05AtanDown ^ 2) 1 4 q11EdgeEndpoint0082P05AtanH2 q11EdgeEndpoint0082P05AtanH1 q11EdgeEndpoint0082P05AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082P05AtanH0_exact : hsum (-q11EdgeEndpoint0082P05AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082P05AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082P05AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082P05AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082P05AtanDown ^ 2)) * q11EdgeEndpoint0082P05AtanH1)) = q11EdgeEndpoint0082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082P05AtanDown ^ 2) 0 5 q11EdgeEndpoint0082P05AtanH1 q11EdgeEndpoint0082P05AtanH0 q11EdgeEndpoint0082P05AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082P05AtanP0_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082P05AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082P05AtanP1_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082P05AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05AtanP0 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05AtanP0 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = q11EdgeEndpoint0082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05AtanDown ^ 2) 0 q11EdgeEndpoint0082P05AtanP0 q11EdgeEndpoint0082P05AtanP1 q11EdgeEndpoint0082P05AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082P05AtanP2_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082P05AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05AtanP1 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05AtanP1 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = q11EdgeEndpoint0082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05AtanDown ^ 2) 1 q11EdgeEndpoint0082P05AtanP1 q11EdgeEndpoint0082P05AtanP2 q11EdgeEndpoint0082P05AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082P05AtanP3_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082P05AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05AtanP2 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05AtanP2 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = q11EdgeEndpoint0082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05AtanDown ^ 2) 2 q11EdgeEndpoint0082P05AtanP2 q11EdgeEndpoint0082P05AtanP3 q11EdgeEndpoint0082P05AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082P05AtanP4_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082P05AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05AtanP3 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05AtanP3 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = q11EdgeEndpoint0082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05AtanDown ^ 2) 3 q11EdgeEndpoint0082P05AtanP3 q11EdgeEndpoint0082P05AtanP4 q11EdgeEndpoint0082P05AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082P05AtanP5_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082P05AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05AtanP4 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05AtanP4 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = q11EdgeEndpoint0082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05AtanDown ^ 2) 4 q11EdgeEndpoint0082P05AtanP4 q11EdgeEndpoint0082P05AtanP5 q11EdgeEndpoint0082P05AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082P05AtanP6_exact : (q11EdgeEndpoint0082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082P05AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082P05AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082P05AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanDown) := pow_two q11EdgeEndpoint0082P05AtanDown
  have hBridge10 : (q11EdgeEndpoint0082P05AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082P05AtanP5 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082P05AtanP5 * (q11EdgeEndpoint0082P05AtanDown ^ 2)) = q11EdgeEndpoint0082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082P05AtanDown ^ 2) 5 q11EdgeEndpoint0082P05AtanP5 q11EdgeEndpoint0082P05AtanP6 q11EdgeEndpoint0082P05AtanP5_exact hBridge19
def q11EdgeEndpoint0082P05AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P05AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P05AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082P05AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082P05AtanSeries_exact : atser q11EdgeEndpoint0082P05AtanRatio = q11EdgeEndpoint0082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082P05AtanRatio q11EdgeEndpoint0082P05AtanDown q11EdgeEndpoint0082P05AtanUp q11EdgeEndpoint0082P05AtanH0 q11EdgeEndpoint0082P05AtanP6 q11EdgeEndpoint0082P05AtanSeries
    q11EdgeEndpoint0082P05AtanDown_exact q11EdgeEndpoint0082P05AtanUp_exact q11EdgeEndpoint0082P05AtanH0_exact q11EdgeEndpoint0082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P05AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082P05AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082P05AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanH0) - ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanH0) + ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082P05AtanUp - q11EdgeEndpoint0082P05AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanH0) + ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P05AtanUp - q11EdgeEndpoint0082P05AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082P05AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082P05AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanH0) - ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanH0) + ((q11EdgeEndpoint0082P05AtanDown * q11EdgeEndpoint0082P05AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082P05AtanUp - q11EdgeEndpoint0082P05AtanDown)) = q11EdgeEndpoint0082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082P05AtanShifted_exact : atanS q11EdgeEndpoint0082P05AtanReduced = q11EdgeEndpoint0082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082P05AtanReduced q11EdgeEndpoint0082P05AtanRatio q11EdgeEndpoint0082P05AtanIndex q11EdgeEndpoint0082P05AtanSeries q11EdgeEndpoint0082P05AtanShifted
    q11EdgeEndpoint0082P05AtanIndex_exact q11EdgeEndpoint0082P05AtanRatio_exact q11EdgeEndpoint0082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082P05AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082P05AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082P05AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082P05AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082P05AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082P05AtanSeries.lo) = q11EdgeEndpoint0082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082P05AtanSeries.hi) = q11EdgeEndpoint0082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082P05AtanPositive_exact : atanP q11EdgeEndpoint0082P05AtanMagnitude = q11EdgeEndpoint0082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082P05AtanMagnitude q11EdgeEndpoint0082P05AtanReduced q11EdgeEndpoint0082P05AtanShifted q11EdgeEndpoint0082P05AtanPositive
    q11EdgeEndpoint0082P05AtanReduced_exact q11EdgeEndpoint0082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P05AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P05AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082P05AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082P05AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082P05AtanShifted.lo = q11EdgeEndpoint0082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082P05AtanShifted.hi = q11EdgeEndpoint0082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082P05AtanValue_exact : atanI q11EdgeEndpoint0082P05AtanArgument = q11EdgeEndpoint0082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082P05AtanArgument q11EdgeEndpoint0082P05AtanMagnitude q11EdgeEndpoint0082P05AtanPositive q11EdgeEndpoint0082P05AtanValue
    q11EdgeEndpoint0082P05AtanMagnitude_exact q11EdgeEndpoint0082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082P05AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082P05AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082P05AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082P05AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082P05AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082P05AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082P05AtanPositive.lo) = q11EdgeEndpoint0082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082P05AtanPositive.hi) = q11EdgeEndpoint0082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082P05 : EV := ⟨⟨((-966189630311 : Rat) / 1099511627776), ((-241547407577 : Rat) / 274877906944)⟩, ⟨((117148112261 : Rat) / 274877906944), ((468592449045 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082P05AtU_exact : edge q11EdgeEndpoint0082P05U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P05 := by
  refine q11Edge082_exact q11EdgeEndpoint0082P05U q11EdgeEndpoint0082Y q11EdgeEndpoint0082P05LogArgument q11EdgeEndpoint0082P05AtanArgument q11EdgeEndpoint0082P05LogValue q11EdgeEndpoint0082P05AtanValue q11EdgeEndpoint0082P05
    q11EdgeEndpoint0082P05LogArgument_exact q11EdgeEndpoint0082P05AtanArgument_exact q11EdgeEndpoint0082P05LogValue_exact q11EdgeEndpoint0082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082P05U = N3.frac (7657) (5000) := by simp only [q11EdgeEndpoint0082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5000 ≤ (7657 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082P05LogValue.lo = N3.frac (117148112261) (137438953472) := by simp only [q11EdgeEndpoint0082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082P05LogValue.hi = N3.frac (468592449045) (549755813888) := by simp only [q11EdgeEndpoint0082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (117148112261 : Int) * (274877906944 : Int) = (117148112261 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) = N3.frac (117148112261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (468592449045 : Int) * (1099511627776 : Int) = (468592449045 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) = N3.frac (468592449045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082P05AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082P05AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((117148112261 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157729794683 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) - (1 : Rat)) = N3.frac (-157729794683) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7657 : Int) * (-157729794683 : Int) * (1374389534720000 : Int) = (-1207737037887731 : Int) * 5000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207737037887731) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1374389534720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1207737037887731 : Int) * 1 + (0 : Int) * 1374389534720000) * (1374389534720000 : Int) = (-1207737037887731 : Int) * 1374389534720000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.lo)) = N3.frac (-1207737037887731) (1374389534720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((468592449045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630919178731 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) - (1 : Rat)) = N3.frac (-630919178731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7657 : Int) * (-630919178731 : Int) * (5497558138880000 : Int) = (-4830948151543267 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4830948151543267) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4830948151543267 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (-4830948151543267 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.hi)) = N3.frac (-4830948151543267) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374389534720000 : Nat) := by decide +kernel
  have hInt79 : (-966189630311 : Int) * 1374389534720000 ≤ (-1207737037887731 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1207737037887731 : Int) * 1099511627776 < ((-966189630311 : Int)+1) * 1374389534720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.lo))) = N3.frac (-966189630311) 1099511627776 := root129_rdn_cert (-966189630311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt83 : ((-966189630308 : Int)-1) * 5497558138880000 < (-4830948151543267 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-4830948151543267 : Int) * 1099511627776 ≤ (-966189630308 : Int) * 5497558138880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.hi))) = N3.frac (-966189630308) 1099511627776 := root129_rup_cert (-966189630308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082P05.g.lo = N3.frac (-966189630311) (1099511627776) := by simp only [q11EdgeEndpoint0082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-966189630311 : Int) * 1099511627776 = (-966189630311 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.lo))) = q11EdgeEndpoint0082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082P05.g.hi = N3.frac (-241547407577) (274877906944) := by simp only [q11EdgeEndpoint0082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-966189630308 : Int) * 274877906944 = (-241547407577 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082P05AtanValue.hi))) = q11EdgeEndpoint0082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082P05.l.lo = N3.frac (117148112261) (274877906944) := by simp only [q11EdgeEndpoint0082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (117148112261 : Int) * 274877906944 = (117148112261 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.lo) = q11EdgeEndpoint0082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082P05.l.hi = N3.frac (468592449045) (1099511627776) := by simp only [q11EdgeEndpoint0082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (468592449045 : Int) * 1099511627776 = (468592449045 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082P05LogValue.hi) = q11EdgeEndpoint0082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082P05.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082P05AtanValue.lo = q11EdgeEndpoint0082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082P05.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082P05AtanValue.hi = q11EdgeEndpoint0082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082P05_exact : edge (q11EdgeEndpoint0082X - pinnedEdge 5) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082P05 := by
  rw [q11EdgeEndpoint0082P05U_exact]
  exact q11EdgeEndpoint0082P05AtU_exact

end Li2Lean.P0.Q11Data
end
