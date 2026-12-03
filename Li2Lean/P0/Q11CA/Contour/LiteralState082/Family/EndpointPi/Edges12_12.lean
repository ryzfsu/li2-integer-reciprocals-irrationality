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

def q11EdgeEndpointPi082F03U : Rat := ((16749 : Rat) / 5000)
def q11EdgeEndpointPi082F03LogArgument : Rat := ((280529001 : Rat) / 25000000)
def q11EdgeEndpointPi082F03AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F03U_exact : q11EdgeEndpointPi082X + frequencyEdge 3 = q11EdgeEndpointPi082F03U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 2 + (7 : Int) * 5000) * (5000 : Int) = (16749 : Int) * 5000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X + frequencyEdge 3) = N3.frac (16749) (5000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082F03U = N3.frac (16749) (5000) := by simp only [q11EdgeEndpointPi082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16749 : Int) * 5000 = (16749 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X + frequencyEdge 3) = q11EdgeEndpointPi082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082F03LogArgument_exact : q11EdgeEndpointPi082F03U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082F03LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082F03U = N3.frac (16749) (5000) := by simp only [q11EdgeEndpointPi082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16749 : Int) * (16749 : Int) * (25000000 : Int) = (280529001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03U * q11EdgeEndpointPi082F03U) = N3.frac (280529001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03U ^ 2) = (q11EdgeEndpointPi082F03U * q11EdgeEndpointPi082F03U) := pow_two q11EdgeEndpointPi082F03U
  have hBridge8 : (q11EdgeEndpointPi082F03U ^ 2) = N3.frac (280529001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((280529001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (280529001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082F03U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (280529001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082F03LogArgument = N3.frac (280529001) (25000000) := by simp only [q11EdgeEndpointPi082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (280529001 : Int) * 25000000 = (280529001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082F03U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082F03AtanArgument_exact : q11EdgeEndpointPi082F03U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F03AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082F03U = N3.frac (16749) (5000) := by simp only [q11EdgeEndpointPi082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082F03U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082F03U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082F03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082F03U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082F03AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082F03LogK : Int := 4
def q11EdgeEndpointPi082F03LogDown : Rat := ((771112246319 : Rat) / 1099511627776)
def q11EdgeEndpointPi082F03LogUp : Rat := ((48194515395 : Rat) / 68719476736)
def q11EdgeEndpointPi082F03LogY : Rat := ((-328399381457 : Rat) / 1870623874095)
theorem q11EdgeEndpointPi082F03LogK_exact : logRed q11EdgeEndpointPi082F03LogArgument = q11EdgeEndpointPi082F03LogK := by
  have hBridge1 : q11EdgeEndpointPi082F03LogArgument = N3.frac (280529001) (25000000) := by simp only [q11EdgeEndpointPi082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10471001 : Int) * 280529001 + (-117496778 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082F03LogArgument.num = (280529001 : Int) ∧ q11EdgeEndpointPi082F03LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (10471001) (-117496778) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 28 ≤ 280529001 := by decide +kernel
  have hInt6 : (280529001 : Nat) < 2 ^ (28 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 280529001 = 28 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 24 ≤ 25000000 := by decide +kernel
  have hInt9 : (25000000 : Nat) < 2 ^ (24 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 25000000 = 24 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (280529001 : Int) * 1 * (400000000 : Int) = (280529001 : Int) * 25000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F03LogArgument / pow2z (4 : Int)) = N3.frac (280529001) (400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (280529001 : Int) * 3 ≤ (4 : Int) * 400000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 400000000 ≤ (280529001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (28 : Int) - 24 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 280529001 : Int) - (Nat.log2 25000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082F03LogDown_exact : rdn (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK) = q11EdgeEndpointPi082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeEndpointPi082F03LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogArgument = N3.frac (280529001) (25000000) := by simp only [q11EdgeEndpointPi082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280529001 : Int) * 1 * (400000000 : Int) = (280529001 : Int) * 25000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK) = N3.frac (280529001) (400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400000000 : Nat) := by decide +kernel
  have hInt17 : (771112246319 : Int) * 400000000 ≤ (280529001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (280529001 : Int) * 1099511627776 < ((771112246319 : Int)+1) * 400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK)) = N3.frac (771112246319) 1099511627776 := root129_rdn_cert (771112246319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F03LogDown = N3.frac (771112246319) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (771112246319 : Int) * 1099511627776 = (771112246319 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK)) = q11EdgeEndpointPi082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F03LogUp_exact : rup (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK) = q11EdgeEndpointPi082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeEndpointPi082F03LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogArgument = N3.frac (280529001) (25000000) := by simp only [q11EdgeEndpointPi082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280529001 : Int) * 1 * (400000000 : Int) = (280529001 : Int) * 25000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK) = N3.frac (280529001) (400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400000000 : Nat) := by decide +kernel
  have hInt17 : ((771112246320 : Int)-1) * 400000000 < (280529001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (280529001 : Int) * 1099511627776 ≤ (771112246320 : Int) * 400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK)) = N3.frac (771112246320) 1099511627776 := root129_rup_cert (771112246320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F03LogUp = N3.frac (48194515395) (68719476736) := by simp only [q11EdgeEndpointPi082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (771112246320 : Int) * 68719476736 = (48194515395 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082F03LogArgument / pow2z q11EdgeEndpointPi082F03LogK)) = q11EdgeEndpointPi082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F03LogY_exact : logCoordinate q11EdgeEndpointPi082F03LogDown = q11EdgeEndpointPi082F03LogY := by
  have hBridge1 : q11EdgeEndpointPi082F03LogDown = N3.frac (771112246319) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((771112246319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328399381457 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082F03LogDown - (1 : Rat)) = N3.frac (-328399381457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((771112246319 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1870623874095 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082F03LogDown + (1 : Rat)) = N3.frac (1870623874095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-328399381457 : Int) * 1099511627776 * (1870623874095 : Int) = (-328399381457 : Int) * 1099511627776 * (1870623874095 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082F03LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F03LogDown + (1 : Rat))) = N3.frac (-328399381457) (1870623874095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082F03LogDown = ((q11EdgeEndpointPi082F03LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082F03LogDown = N3.frac (-328399381457) (1870623874095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-328399381457 : Int) * 1870623874095 = (-328399381457 : Int) * 1870623874095 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082F03LogDown = q11EdgeEndpointPi082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082F03LogH0 : Rat := ((647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636 : Rat) / 641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875)
def q11EdgeEndpointPi082F03LogH1 : Rat := ((62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889 : Rat) / 183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875)
def q11EdgeEndpointPi082F03LogH2 : Rat := ((10709909257059931527374695440569098534585655611730472873875501966583874336 : Rat) / 52368364698765783301911562383002970869466738053407561990938286052860921875)
def q11EdgeEndpointPi082F03LogH3 : Rat := ((15333455703145174044017775803243689621306839885823 : Rat) / 104759666426699047693806085091442116635551673633125)
def q11EdgeEndpointPi082F03LogH4 : Rat := ((487187479572198917182036 : Rat) / 4276841162408450059195475)
def q11EdgeEndpointPi082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F03LogP1 : Rat := ((107846153741340195442849 : Rat) / 3499233678334186412069025)
def q11EdgeEndpointPi082F03LogP2 : Rat := ((11630792876800785835144077399035553227225236801 : Rat) / 12244636335588200379795516439259468178181364450625)
def q11EdgeEndpointPi082F03LogP3 : Rat := ((1254336276725141964139971490097529724186806026991408623097985087086049 : Rat) / 42846843844444731792473096495184248893200058407333459810767688588704390625)
def q11EdgeEndpointPi082F03LogP4 : Rat := ((135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601 : Rat) / 149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625)
def q11EdgeEndpointPi082F03LogP5 : Rat := ((14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249 : Rat) / 524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625)
def q11EdgeEndpointPi082F03LogP6 : Rat := ((1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401 : Rat) / 1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625)
theorem q11EdgeEndpointPi082F03LogH6_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 6 0 = q11EdgeEndpointPi082F03LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082F03LogH5_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 5 1 = q11EdgeEndpointPi082F03LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107846153741340195442849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3499233678334186412069025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH6)) = q11EdgeEndpointPi082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 5 0 q11EdgeEndpointPi082F03LogH6 q11EdgeEndpointPi082F03LogH5 q11EdgeEndpointPi082F03LogH6_exact hBridge32
theorem q11EdgeEndpointPi082F03LogH4_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 4 2 = q11EdgeEndpointPi082F03LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH4 = N3.frac (487187479572198917182036) (4276841162408450059195475) := by simp only [q11EdgeEndpointPi082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38491570461676050532759275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107846153741340195442849 : Int) * (1 : Int) * (38491570461676050532759275 : Int) = (107846153741340195442849 : Int) * 3499233678334186412069025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH5) = N3.frac (107846153741340195442849) (38491570461676050532759275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38491570461676050532759275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4276841162408450059195475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38491570461676050532759275 + (107846153741340195442849 : Int) * 9) * (4276841162408450059195475 : Int) = (487187479572198917182036 : Int) * 9 * 38491570461676050532759275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH5)) = N3.frac (487187479572198917182036) (4276841162408450059195475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4276841162408450059195475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4276841162408450059195475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (487187479572198917182036 : Int) * 4276841162408450059195475 = (487187479572198917182036 : Int) * 4276841162408450059195475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH5)) = q11EdgeEndpointPi082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 4 1 q11EdgeEndpointPi082F03LogH5 q11EdgeEndpointPi082F03LogH4 q11EdgeEndpointPi082F03LogH5_exact hBridge32
theorem q11EdgeEndpointPi082F03LogH3_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 3 3 = q11EdgeEndpointPi082F03LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH3 = N3.frac (15333455703145174044017775803243689621306839885823) (104759666426699047693806085091442116635551673633125) := by simp only [q11EdgeEndpointPi082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F03LogH4 = N3.frac (487187479572198917182036) (4276841162408450059195475) := by simp only [q11EdgeEndpointPi082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4276841162408450059195475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14965666632385578241972297870206016662221667661875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107846153741340195442849 : Int) * (487187479572198917182036 : Int) * (14965666632385578241972297870206016662221667661875 : Int) = (52541295822799400292211133291096137012167460564 : Int) * 3499233678334186412069025 * 4276841162408450059195475 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH4) = N3.frac (52541295822799400292211133291096137012167460564) (14965666632385578241972297870206016662221667661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14965666632385578241972297870206016662221667661875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104759666426699047693806085091442116635551673633125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14965666632385578241972297870206016662221667661875 + (52541295822799400292211133291096137012167460564 : Int) * 7) * (104759666426699047693806085091442116635551673633125 : Int) = (15333455703145174044017775803243689621306839885823 : Int) * 7 * 14965666632385578241972297870206016662221667661875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH4)) = N3.frac (15333455703145174044017775803243689621306839885823) (104759666426699047693806085091442116635551673633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104759666426699047693806085091442116635551673633125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104759666426699047693806085091442116635551673633125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15333455703145174044017775803243689621306839885823 : Int) * 104759666426699047693806085091442116635551673633125 = (15333455703145174044017775803243689621306839885823 : Int) * 104759666426699047693806085091442116635551673633125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH4)) = q11EdgeEndpointPi082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 3 2 q11EdgeEndpointPi082F03LogH4 q11EdgeEndpointPi082F03LogH3 q11EdgeEndpointPi082F03LogH4_exact hBridge32
theorem q11EdgeEndpointPi082F03LogH2_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 2 4 = q11EdgeEndpointPi082F03LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH2 = N3.frac (10709909257059931527374695440569098534585655611730472873875501966583874336) (52368364698765783301911562383002970869466738053407561990938286052860921875) := by simp only [q11EdgeEndpointPi082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F03LogH3 = N3.frac (15333455703145174044017775803243689621306839885823) (104759666426699047693806085091442116635551673633125) := by simp only [q11EdgeEndpointPi082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104759666426699047693806085091442116635551673633125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107846153741340195442849 : Int) * (15333455703145174044017775803243689621306839885823 : Int) * (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) = (236236317306774866992382963968504360692308001048960475687844756011689961 : Int) * 3499233678334186412069025 * 104759666426699047693806085091442116635551673633125 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH3) = N3.frac (236236317306774866992382963968504360692308001048960475687844756011689961) (52368364698765783301911562383002970869466738053407561990938286052860921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52368364698765783301911562383002970869466738053407561990938286052860921875 + (236236317306774866992382963968504360692308001048960475687844756011689961 : Int) * 5) * (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) = (10709909257059931527374695440569098534585655611730472873875501966583874336 : Int) * 5 * 52368364698765783301911562383002970869466738053407561990938286052860921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH3)) = N3.frac (10709909257059931527374695440569098534585655611730472873875501966583874336) (52368364698765783301911562383002970869466738053407561990938286052860921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10709909257059931527374695440569098534585655611730472873875501966583874336 : Int) * 52368364698765783301911562383002970869466738053407561990938286052860921875 = (10709909257059931527374695440569098534585655611730472873875501966583874336 : Int) * 52368364698765783301911562383002970869466738053407561990938286052860921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH3)) = q11EdgeEndpointPi082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 2 3 q11EdgeEndpointPi082F03LogH3 q11EdgeEndpointPi082F03LogH2 q11EdgeEndpointPi082F03LogH3_exact hBridge32
theorem q11EdgeEndpointPi082F03LogH1_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 1 5 = q11EdgeEndpointPi082F03LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH1 = N3.frac (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889) (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875) := by simp only [q11EdgeEndpointPi082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F03LogH2 = N3.frac (10709909257059931527374695440569098534585655611730472873875501966583874336) (52368364698765783301911562383002970869466738053407561990938286052860921875) := by simp only [q11EdgeEndpointPi082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52368364698765783301911562383002970869466738053407561990938286052860921875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107846153741340195442849 : Int) * (10709909257059931527374695440569098534585655611730472873875501966583874336 : Int) * (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) = (1155022520292687927474762462582355580576463326472522064664163137800308614326094462505437685823264 : Int) * 3499233678334186412069025 * 52368364698765783301911562383002970869466738053407561990938286052860921875 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH2) = N3.frac (1155022520292687927474762462582355580576463326472522064664163137800308614326094462505437685823264) (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 + (1155022520292687927474762462582355580576463326472522064664163137800308614326094462505437685823264 : Int) * 3) * (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) = (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889 : Int) * 3 * 183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH2)) = N3.frac (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889) (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889 : Int) * 183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 = (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889 : Int) * 183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH2)) = q11EdgeEndpointPi082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 1 4 q11EdgeEndpointPi082F03LogH2 q11EdgeEndpointPi082F03LogH1 q11EdgeEndpointPi082F03LogH2_exact hBridge32
theorem q11EdgeEndpointPi082F03LogH0_exact : hsum (q11EdgeEndpointPi082F03LogY ^ 2) 0 6 = q11EdgeEndpointPi082F03LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge8 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F03LogH0 = N3.frac (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636) (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875) := by simp only [q11EdgeEndpointPi082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F03LogH1 = N3.frac (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889) (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875) := by simp only [q11EdgeEndpointPi082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107846153741340195442849 : Int) * (62238070998028804550375330859772214382908239963466619793411183299575083737988312882911200229963889 : Int) * (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) = (6712136573417860871611460223726808946590138594187000137512718819256554767174984611877423424037108475618833424857633279761 : Int) * 3499233678334186412069025 * 183249145433208349868701705191569576406995329910982293186241060485324325370986655261217287632421875 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH1) = N3.frac (6712136573417860871611460223726808946590138594187000137512718819256554767174984611877423424037108475618833424857633279761) (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 + (6712136573417860871611460223726808946590138594187000137512718819256554767174984611877423424037108475618833424857633279761 : Int) * 1) * (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) = (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636 : Int) * 1 * 641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH1)) = N3.frac (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636) (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636 : Int) * 641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 = (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636 : Int) * 641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F03LogY ^ 2) * q11EdgeEndpointPi082F03LogH1)) = q11EdgeEndpointPi082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 0 5 q11EdgeEndpointPi082F03LogH1 q11EdgeEndpointPi082F03LogH0 q11EdgeEndpointPi082F03LogH1_exact hBridge32
theorem q11EdgeEndpointPi082F03LogP0_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F03LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F03LogP1_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F03LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP1 = N3.frac (107846153741340195442849) (3499233678334186412069025) := by simp only [q11EdgeEndpointPi082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge10 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (107846153741340195442849 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1 * 3499233678334186412069025 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogP0 * (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107846153741340195442849 : Int) * 3499233678334186412069025 = (107846153741340195442849 : Int) * 3499233678334186412069025 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03LogP0 * (q11EdgeEndpointPi082F03LogY ^ 2)) = q11EdgeEndpointPi082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 0 q11EdgeEndpointPi082F03LogP0 q11EdgeEndpointPi082F03LogP1 q11EdgeEndpointPi082F03LogP0_exact hBridge19
theorem q11EdgeEndpointPi082F03LogP2_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F03LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP2 = N3.frac (11630792876800785835144077399035553227225236801) (12244636335588200379795516439259468178181364450625) := by simp only [q11EdgeEndpointPi082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03LogP1 = N3.frac (107846153741340195442849) (3499233678334186412069025) := by simp only [q11EdgeEndpointPi082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge10 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge9.trans hBridge8
  have hInt11 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12244636335588200379795516439259468178181364450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107846153741340195442849 : Int) * (107846153741340195442849 : Int) * (12244636335588200379795516439259468178181364450625 : Int) = (11630792876800785835144077399035553227225236801 : Int) * 3499233678334186412069025 * 3499233678334186412069025 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogP1 * (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (11630792876800785835144077399035553227225236801) (12244636335588200379795516439259468178181364450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12244636335588200379795516439259468178181364450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12244636335588200379795516439259468178181364450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11630792876800785835144077399035553227225236801 : Int) * 12244636335588200379795516439259468178181364450625 = (11630792876800785835144077399035553227225236801 : Int) * 12244636335588200379795516439259468178181364450625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03LogP1 * (q11EdgeEndpointPi082F03LogY ^ 2)) = q11EdgeEndpointPi082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 1 q11EdgeEndpointPi082F03LogP1 q11EdgeEndpointPi082F03LogP2 q11EdgeEndpointPi082F03LogP1_exact hBridge19
theorem q11EdgeEndpointPi082F03LogP3_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F03LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP3 = N3.frac (1254336276725141964139971490097529724186806026991408623097985087086049) (42846843844444731792473096495184248893200058407333459810767688588704390625) := by simp only [q11EdgeEndpointPi082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03LogP2 = N3.frac (11630792876800785835144077399035553227225236801) (12244636335588200379795516439259468178181364450625) := by simp only [q11EdgeEndpointPi082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge10 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge9.trans hBridge8
  have hInt11 : (12244636335588200379795516439259468178181364450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42846843844444731792473096495184248893200058407333459810767688588704390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11630792876800785835144077399035553227225236801 : Int) * (107846153741340195442849 : Int) * (42846843844444731792473096495184248893200058407333459810767688588704390625 : Int) = (1254336276725141964139971490097529724186806026991408623097985087086049 : Int) * 12244636335588200379795516439259468178181364450625 * 3499233678334186412069025 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogP2 * (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (1254336276725141964139971490097529724186806026991408623097985087086049) (42846843844444731792473096495184248893200058407333459810767688588704390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42846843844444731792473096495184248893200058407333459810767688588704390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42846843844444731792473096495184248893200058407333459810767688588704390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1254336276725141964139971490097529724186806026991408623097985087086049 : Int) * 42846843844444731792473096495184248893200058407333459810767688588704390625 = (1254336276725141964139971490097529724186806026991408623097985087086049 : Int) * 42846843844444731792473096495184248893200058407333459810767688588704390625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03LogP2 * (q11EdgeEndpointPi082F03LogY ^ 2)) = q11EdgeEndpointPi082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 2 q11EdgeEndpointPi082F03LogP2 q11EdgeEndpointPi082F03LogP3 q11EdgeEndpointPi082F03LogP2_exact hBridge19
theorem q11EdgeEndpointPi082F03LogP4_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F03LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP4 = N3.frac (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601) (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625) := by simp only [q11EdgeEndpointPi082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03LogP3 = N3.frac (1254336276725141964139971490097529724186806026991408623097985087086049) (42846843844444731792473096495184248893200058407333459810767688588704390625) := by simp only [q11EdgeEndpointPi082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge10 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge9.trans hBridge8
  have hInt11 : (42846843844444731792473096495184248893200058407333459810767688588704390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1254336276725141964139971490097529724186806026991408623097985087086049 : Int) * (107846153741340195442849 : Int) * (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 : Int) = (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601 : Int) * 42846843844444731792473096495184248893200058407333459810767688588704390625 * 3499233678334186412069025 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogP3 * (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601) (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601 : Int) * 149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 = (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601 : Int) * 149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03LogP3 * (q11EdgeEndpointPi082F03LogY ^ 2)) = q11EdgeEndpointPi082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 3 q11EdgeEndpointPi082F03LogP3 q11EdgeEndpointPi082F03LogP4 q11EdgeEndpointPi082F03LogP3_exact hBridge19
theorem q11EdgeEndpointPi082F03LogP5_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F03LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP5 = N3.frac (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249) (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625) := by simp only [q11EdgeEndpointPi082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03LogP4 = N3.frac (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601) (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625) := by simp only [q11EdgeEndpointPi082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge10 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge9.trans hBridge8
  have hInt11 : (149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (135275342943039899749832149646358040997463572533381521355533627912860450517280145270524713601 : Int) * (107846153741340195442849 : Int) * (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 : Int) = (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249 : Int) * 149931118990806831710755940611284198878450724472621876243288140397083538939898172486450508062890625 * 3499233678334186412069025 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogP4 * (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249) (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249 : Int) * 524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 = (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249 : Int) * 524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03LogP4 * (q11EdgeEndpointPi082F03LogY ^ 2)) = q11EdgeEndpointPi082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 4 q11EdgeEndpointPi082F03LogP4 q11EdgeEndpointPi082F03LogP5 q11EdgeEndpointPi082F03LogP4_exact hBridge19
theorem q11EdgeEndpointPi082F03LogP6_exact : (q11EdgeEndpointPi082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F03LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082F03LogP6 = N3.frac (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401) (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625) := by simp only [q11EdgeEndpointPi082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03LogP5 = N3.frac (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249) (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625) := by simp only [q11EdgeEndpointPi082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge10 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge9.trans hBridge8
  have hInt11 : (524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14588925432447600489516683255383318782606397846979312624461093716478856210889644672557886068900740939191091088489249 : Int) * (107846153741340195442849 : Int) * (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 : Int) = (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401 : Int) * 524644021002961580627787333788419366704129685474275021867953140646642240167062670088736161677807902291460484636228525390625 * 3499233678334186412069025 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03LogP5 * (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401) (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401 : Int) * 1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 = (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401 : Int) * 1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03LogP5 * (q11EdgeEndpointPi082F03LogY ^ 2)) = q11EdgeEndpointPi082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03LogY ^ 2) 5 q11EdgeEndpointPi082F03LogP5 q11EdgeEndpointPi082F03LogP6 q11EdgeEndpointPi082F03LogP5_exact hBridge19
def q11EdgeEndpointPi082F03LogPositive : QI := ⟨((2658400626329 : Rat) / 1099511627776), ((2658400627015 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082F03LogPositive_exact : logPos q11EdgeEndpointPi082F03LogArgument q11EdgeEndpointPi082F03LogK = q11EdgeEndpointPi082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082F03LogArgument q11EdgeEndpointPi082F03LogK q11EdgeEndpointPi082F03LogDown q11EdgeEndpointPi082F03LogUp q11EdgeEndpointPi082F03LogY q11EdgeEndpointPi082F03LogH0 q11EdgeEndpointPi082F03LogP6 q11EdgeEndpointPi082F03LogPositive
    q11EdgeEndpointPi082F03LogDown_exact q11EdgeEndpointPi082F03LogUp_exact q11EdgeEndpointPi082F03LogY_exact q11EdgeEndpointPi082F03LogH0_exact q11EdgeEndpointPi082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03LogDown = N3.frac (771112246319) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F03LogUp = N3.frac (48194515395) (68719476736) := by simp only [q11EdgeEndpointPi082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F03LogY = N3.frac (-328399381457) (1870623874095) := by simp only [q11EdgeEndpointPi082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F03LogH0 = N3.frac (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636) (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875) := by simp only [q11EdgeEndpointPi082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082F03LogP6 = N3.frac (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401) (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625) := by simp only [q11EdgeEndpointPi082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (771112246319 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1870623874095 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-328399381457 : Int) * 1 < (0 : Int) * 1870623874095 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpointPi082F03LogY) = N3.frac (328399381457) (1870623874095) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-328399381457) (1870623874095))
  have hInt18 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-328399381457 : Int) * (647943717799259792750018201520683812696081976396078693531677668498485959415807136942554954363580100165181647980248053201636 : Int) * (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) = (-212784316144225877231555990404884140881065764575838316996099613170402683013150268840341141154230567982319756724761374024845690900463652 : Int) * 1870623874095 * 641231581225841931878406741296957003749491837801891693394164949679229404648632152330677530939542991689562814555390419921875 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0) = N3.frac (-212784316144225877231555990404884140881065764575838316996099613170402683013150268840341141154230567982319756724761374024845690900463652) (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-212784316144225877231555990404884140881065764575838316996099613170402683013150268840341141154230567982319756724761374024845690900463652 : Int) * (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) = (-425568632288451754463111980809768281762131529151676633992199226340805366026300537680682282308461135964639513449522748049691381800927304 : Int) * 1 * 1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) = N3.frac (-425568632288451754463111980809768281762131529151676633992199226340805366026300537680682282308461135964639513449522748049691381800927304) (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3434188631816699675646735242130648832307495928144333898045754310361724539816181557852640449880388184150178774005775470332913995352432741782861791495921630859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (328399381457 : Int) * (1573359495108691918267145631426988320557821329992038464818147117615607950302285753479147981514280509845612116997178920492314606509930430401 : Int) * (3434188631816699675646735242130648832307495928144333898045754310361724539816181557852640449880388184150178774005775470332913995352432741782861791495921630859375 : Int) = (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * 1870623874095 * 1835852027430231403665311746567842754039153713116041571112617138075735855651218237133316260323064357201445436097132883007183501533109541152587890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) = N3.frac (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257) (3434188631816699675646735242130648832307495928144333898045754310361724539816181557852640449880388184150178774005775470332913995352432741782861791495921630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1870623874095 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-328399381457 : Int) * (-328399381457 : Int) * (3499233678334186412069025 : Int) = (107846153741340195442849 : Int) * 1870623874095 * 1870623874095 := by decide +kernel
  have hBridge37 : (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) = N3.frac (107846153741340195442849) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpointPi082F03LogY ^ 2) = (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogY) := pow_two q11EdgeEndpointPi082F03LogY
  have hBridge39 : (q11EdgeEndpointPi082F03LogY ^ 2) = N3.frac (107846153741340195442849) (3499233678334186412069025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3499233678334186412069025 - (107846153741340195442849 : Int) * 1) * (3499233678334186412069025 : Int) = (3391387524592846216626176 : Int) * 1 * 3499233678334186412069025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2)) = N3.frac (3391387524592846216626176) (3499233678334186412069025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3434188631816699675646735242130648832307495928144333898045754310361724539816181557852640449880388184150178774005775470332913995352432741782861791495921630859375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3499233678334186412069025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3328347162166699424453735510462766627227837087268656619456029733108855612909615208983934825999893832912271907064997879891896571839556302122194357452800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3391387524592846216626176 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * 3499233678334186412069025 * (3328347162166699424453735510462766627227837087268656619456029733108855612909615208983934825999893832912271907064997879891896571839556302122194357452800000000000 : Int) = (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * 3434188631816699675646735242130648832307495928144333898045754310361724539816181557852640449880388184150178774005775470332913995352432741782861791495921630859375 * (3391387524592846216626176 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))) = N3.frac (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257) (3328347162166699424453735510462766627227837087268656619456029733108855612909615208983934825999893832912271907064997879891896571839556302122194357452800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3328347162166699424453735510462766627227837087268656619456029733108855612909615208983934825999893832912271907064997879891896571839556302122194357452800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * (1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 : Int) = (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * 1 * 3328347162166699424453735510462766627227837087268656619456029733108855612909615208983934825999893832912271907064997879891896571839556302122194357452800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2)))) = N3.frac (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257) (1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeEndpointPi082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeEndpointPi082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpointPi082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpointPi082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((48194515395 : Int) * 1099511627776 - (771112246319 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeEndpointPi082F03LogUp - q11EdgeEndpointPi082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (771112246319 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (771112246319 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (771112246319 : Int) = (1 : Int) * 1099511627776 * (771112246319 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F03LogUp - q11EdgeEndpointPi082F03LogDown) / q11EdgeEndpointPi082F03LogDown) = N3.frac (1) (771112246319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3661181878383369366899109061509043289950620795995522281401632706419741174200576729882328308599883216203499097771497667881086229023511932334413793198080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-425568632288451754463111980809768281762131529151676633992199226340805366026300537680682282308461135964639513449522748049691381800927304 : Int) * 1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 - (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * 1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125) * (3661181878383369366899109061509043289950620795995522281401632706419741174200576729882328308599883216203499097771497667881086229023511932334413793198080000000000 : Int) = (-1298941336497704669643207711736613499198372920088983530000801914083397851657684961833433565988357162425861527425477550537028440153838521271265375260191622201919 : Int) * 1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 * 1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) = N3.frac (-1298941336497704669643207711736613499198372920088983530000801914083397851657684961833433565988357162425861527425477550537028440153838521271265375260191622201919) (3661181878383369366899109061509043289950620795995522281401632706419741174200576729882328308599883216203499097771497667881086229023511932334413793198080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpointPi082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3661181878383369366899109061509043289950620795995522281401632706419741174200576729882328308599883216203499097771497667881086229023511932334413793198080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1298941336497704669643207711736613499198372920088983530000801914083397851657684961833433565988357162425861527425477550537028440153838521271265375260191622201919 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3661181878383369366899109061509043289950620795995522281401632706419741174200576729882328308599883216203499097771497667881086229023511932334413793198080000000000) * (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 : Int) = (432227062967611501538474587198946786600763992950479235887784226120257226280817650058202351968144504647199256531957405385514840185779404404054982150837759065142930775453 : Int) * 3661181878383369366899109061509043289950620795995522281401632706419741174200576729882328308599883216203499097771497667881086229023511932334413793198080000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogK : Rat) * L2.lo)) = N3.frac (432227062967611501538474587198946786600763992950479235887784226120257226280817650058202351968144504647199256531957405385514840185779404404054982150837759065142930775453) (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-425568632288451754463111980809768281762131529151676633992199226340805366026300537680682282308461135964639513449522748049691381800927304 : Int) * 1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 + (516690285003192242943305424645562664727551761972906514580831369413793079568282237615815382876659789645689617787417873703635098700107498871790188474257 : Int) * 1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125) * (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 : Int) = (-6494706671121337078145809213930348153789485976438778886600066249638699131184977058664958602393847388842792264922216161361948979289220434953961901121573964575941 : Int) * 1199503104664747103738484298881078135188517862516556008616592758036420836478064679035390186442297136343136381740456482279506679736328125 * 1664173581083349712226867755231383313613918543634328309728014866554427806454807604491967412999946916456135953532498939945948285919778151061097178726400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) = N3.frac (-6494706671121337078145809213930348153789485976438778886600066249638699131184977058664958602393847388842792264922216161361948979289220434953961901121573964575941) (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (771112246319 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6494706671121337078145809213930348153789485976438778886600066249638699131184977058664958602393847388842792264922216161361948979289220434953961901121573964575941 : Int) * 771112246319 + (1 : Int) * 18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000) * (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 : Int) = (-6494706671097597461145427781768040270472886434753173429126538497528596070250089727835597314938887957625475872410024666120841887135100671761985106599973964575941 : Int) * 18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 * 771112246319 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogUp - q11EdgeEndpointPi082F03LogDown) / q11EdgeEndpointPi082F03LogDown)) = N3.frac (-6494706671097597461145427781768040270472886434753173429126538497528596070250089727835597314938887957625475872410024666120841887135100671761985106599973964575941) (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpointPi082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6494706671097597461145427781768040270472886434753173429126538497528596070250089727835597314938887957625475872410024666120841887135100671761985106599973964575941 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000) * (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 : Int) = (432227063078851012155113595152879351179445246338388660562359260190650816453340772474803575976805729150143380857048818968409081353645829091085875649680087044443148313187 : Int) * 18305909391916846834495545307545216449753103979977611407008163532098705871002883649411641542999416081017495488857488339405431145117559661672068965990400000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogUp - q11EdgeEndpointPi082F03LogDown) / q11EdgeEndpointPi082F03LogDown)) + ((q11EdgeEndpointPi082F03LogK : Rat) * L2.hi)) = N3.frac (432227063078851012155113595152879351179445246338388660562359260190650816453340772474803575976805729150143380857048818968409081353645829091085875649680087044443148313187) (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2658400626329 : Int) * 178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 ≤ (432227062967611501538474587198946786600763992950479235887784226120257226280817650058202351968144504647199256531957405385514840185779404404054982150837759065142930775453 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (432227062967611501538474587198946786600763992950479235887784226120257226280817650058202351968144504647199256531957405385514840185779404404054982150837759065142930775453 : Int) * 1099511627776 < ((2658400626329 : Int)+1) * 178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogK : Rat) * L2.lo))) = N3.frac (2658400626329) 1099511627776 := root129_rdn_cert (2658400626329 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2658400627015 : Int)-1) * 178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 < (432227063078851012155113595152879351179445246338388660562359260190650816453340772474803575976805729150143380857048818968409081353645829091085875649680087044443148313187 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (432227063078851012155113595152879351179445246338388660562359260190650816453340772474803575976805729150143380857048818968409081353645829091085875649680087044443148313187 : Int) * 1099511627776 ≤ (2658400627015 : Int) * 178768646405437957368120559643996254392120156054468861396564096993151424521512535638785561943353672666186479383373909564506163526538668571016298496000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogUp - q11EdgeEndpointPi082F03LogDown) / q11EdgeEndpointPi082F03LogDown)) + ((q11EdgeEndpointPi082F03LogK : Rat) * L2.hi))) = N3.frac (2658400627015) 1099511627776 := root129_rup_cert (2658400627015 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpointPi082F03LogPositive.lo = N3.frac (2658400626329) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpointPi082F03LogPositive.hi = N3.frac (2658400627015) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2658400626329 : Int) * 1099511627776 = (2658400626329 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) - ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2658400627015 : Int) * 1099511627776 = (2658400627015 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F03LogY * q11EdgeEndpointPi082F03LogH0)) + ((2 : Rat) * (((-q11EdgeEndpointPi082F03LogY) * q11EdgeEndpointPi082F03LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F03LogY ^ 2))))) + ((q11EdgeEndpointPi082F03LogUp - q11EdgeEndpointPi082F03LogDown) / q11EdgeEndpointPi082F03LogDown)) + ((q11EdgeEndpointPi082F03LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpointPi082F03LogValue : QI := ⟨((2658400626329 : Rat) / 1099511627776), ((2658400627015 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpointPi082F03LogValue_exact : logI q11EdgeEndpointPi082F03LogArgument = q11EdgeEndpointPi082F03LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082F03LogArgument q11EdgeEndpointPi082F03LogK q11EdgeEndpointPi082F03LogPositive q11EdgeEndpointPi082F03LogValue q11EdgeEndpointPi082F03LogK_exact q11EdgeEndpointPi082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03LogArgument = N3.frac (280529001) (25000000) := by simp only [q11EdgeEndpointPi082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (280529001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F03LogPositive.lo = N3.frac (2658400626329) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F03LogPositive.hi = N3.frac (2658400627015) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F03LogValue.lo = N3.frac (2658400626329) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F03LogValue.hi = N3.frac (2658400627015) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2658400626329 : Int) * 1099511627776 = (2658400626329 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F03LogPositive.lo = q11EdgeEndpointPi082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2658400627015 : Int) * 1099511627776 = (2658400627015 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F03LogPositive.hi = q11EdgeEndpointPi082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082F03AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082F03AtanArgument = q11EdgeEndpointPi082F03AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F03AtanArgument = q11EdgeEndpointPi082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F03AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082F03AtanMagnitude = q11EdgeEndpointPi082F03AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082F03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F03AtanMagnitude = q11EdgeEndpointPi082F03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F03AtanIndex_exact : atIdx q11EdgeEndpointPi082F03AtanReduced = q11EdgeEndpointPi082F03AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082F03AtanIndex]
theorem q11EdgeEndpointPi082F03AtanRatio_exact : (q11EdgeEndpointPi082F03AtanReduced - (q11EdgeEndpointPi082F03AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082F03AtanReduced * ((q11EdgeEndpointPi082F03AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082F03AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F03AtanReduced - ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F03AtanReduced * ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082F03AtanReduced * ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F03AtanReduced - ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F03AtanReduced * ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082F03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F03AtanReduced - ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F03AtanReduced * ((q11EdgeEndpointPi082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082F03AtanDown_exact : rdn q11EdgeEndpointPi082F03AtanRatio = q11EdgeEndpointPi082F03AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082F03AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082F03AtanRatio) = q11EdgeEndpointPi082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082F03AtanUp_exact : rup q11EdgeEndpointPi082F03AtanRatio = q11EdgeEndpointPi082F03AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082F03AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082F03AtanRatio) = q11EdgeEndpointPi082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082F03AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082F03AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082F03AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082F03AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F03AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F03AtanH6_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082F03AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082F03AtanH5_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082F03AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH6)) = q11EdgeEndpointPi082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F03AtanDown ^ 2) 5 0 q11EdgeEndpointPi082F03AtanH6 q11EdgeEndpointPi082F03AtanH5 q11EdgeEndpointPi082F03AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082F03AtanH4_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082F03AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH5)) = q11EdgeEndpointPi082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F03AtanDown ^ 2) 4 1 q11EdgeEndpointPi082F03AtanH5 q11EdgeEndpointPi082F03AtanH4 q11EdgeEndpointPi082F03AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082F03AtanH3_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082F03AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F03AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH4)) = q11EdgeEndpointPi082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F03AtanDown ^ 2) 3 2 q11EdgeEndpointPi082F03AtanH4 q11EdgeEndpointPi082F03AtanH3 q11EdgeEndpointPi082F03AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082F03AtanH2_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082F03AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F03AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH3)) = q11EdgeEndpointPi082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F03AtanDown ^ 2) 2 3 q11EdgeEndpointPi082F03AtanH3 q11EdgeEndpointPi082F03AtanH2 q11EdgeEndpointPi082F03AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082F03AtanH1_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082F03AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F03AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH2)) = q11EdgeEndpointPi082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F03AtanDown ^ 2) 1 4 q11EdgeEndpointPi082F03AtanH2 q11EdgeEndpointPi082F03AtanH1 q11EdgeEndpointPi082F03AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082F03AtanH0_exact : hsum (-q11EdgeEndpointPi082F03AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082F03AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F03AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F03AtanDown ^ 2)) * q11EdgeEndpointPi082F03AtanH1)) = q11EdgeEndpointPi082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F03AtanDown ^ 2) 0 5 q11EdgeEndpointPi082F03AtanH1 q11EdgeEndpointPi082F03AtanH0 q11EdgeEndpointPi082F03AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082F03AtanP0_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F03AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F03AtanP1_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F03AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03AtanP0 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03AtanP0 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = q11EdgeEndpointPi082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03AtanDown ^ 2) 0 q11EdgeEndpointPi082F03AtanP0 q11EdgeEndpointPi082F03AtanP1 q11EdgeEndpointPi082F03AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082F03AtanP2_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F03AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03AtanP1 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03AtanP1 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = q11EdgeEndpointPi082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03AtanDown ^ 2) 1 q11EdgeEndpointPi082F03AtanP1 q11EdgeEndpointPi082F03AtanP2 q11EdgeEndpointPi082F03AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082F03AtanP3_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F03AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03AtanP2 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03AtanP2 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = q11EdgeEndpointPi082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03AtanDown ^ 2) 2 q11EdgeEndpointPi082F03AtanP2 q11EdgeEndpointPi082F03AtanP3 q11EdgeEndpointPi082F03AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082F03AtanP4_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F03AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03AtanP3 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03AtanP3 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = q11EdgeEndpointPi082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03AtanDown ^ 2) 3 q11EdgeEndpointPi082F03AtanP3 q11EdgeEndpointPi082F03AtanP4 q11EdgeEndpointPi082F03AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082F03AtanP5_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F03AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03AtanP4 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03AtanP4 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = q11EdgeEndpointPi082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03AtanDown ^ 2) 4 q11EdgeEndpointPi082F03AtanP4 q11EdgeEndpointPi082F03AtanP5 q11EdgeEndpointPi082F03AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082F03AtanP6_exact : (q11EdgeEndpointPi082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F03AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082F03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F03AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanDown) := pow_two q11EdgeEndpointPi082F03AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F03AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F03AtanP5 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F03AtanP5 * (q11EdgeEndpointPi082F03AtanDown ^ 2)) = q11EdgeEndpointPi082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F03AtanDown ^ 2) 5 q11EdgeEndpointPi082F03AtanP5 q11EdgeEndpointPi082F03AtanP6 q11EdgeEndpointPi082F03AtanP5_exact hBridge19
def q11EdgeEndpointPi082F03AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F03AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F03AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F03AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082F03AtanSeries_exact : atser q11EdgeEndpointPi082F03AtanRatio = q11EdgeEndpointPi082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082F03AtanRatio q11EdgeEndpointPi082F03AtanDown q11EdgeEndpointPi082F03AtanUp q11EdgeEndpointPi082F03AtanH0 q11EdgeEndpointPi082F03AtanP6 q11EdgeEndpointPi082F03AtanSeries
    q11EdgeEndpointPi082F03AtanDown_exact q11EdgeEndpointPi082F03AtanUp_exact q11EdgeEndpointPi082F03AtanH0_exact q11EdgeEndpointPi082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F03AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F03AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F03AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanH0) - ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanH0) + ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082F03AtanUp - q11EdgeEndpointPi082F03AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanH0) + ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F03AtanUp - q11EdgeEndpointPi082F03AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082F03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082F03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanH0) - ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanH0) + ((q11EdgeEndpointPi082F03AtanDown * q11EdgeEndpointPi082F03AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F03AtanUp - q11EdgeEndpointPi082F03AtanDown)) = q11EdgeEndpointPi082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082F03AtanShifted_exact : atanS q11EdgeEndpointPi082F03AtanReduced = q11EdgeEndpointPi082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082F03AtanReduced q11EdgeEndpointPi082F03AtanRatio q11EdgeEndpointPi082F03AtanIndex q11EdgeEndpointPi082F03AtanSeries q11EdgeEndpointPi082F03AtanShifted
    q11EdgeEndpointPi082F03AtanIndex_exact q11EdgeEndpointPi082F03AtanRatio_exact q11EdgeEndpointPi082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F03AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082F03AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082F03AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082F03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082F03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082F03AtanSeries.lo) = q11EdgeEndpointPi082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082F03AtanSeries.hi) = q11EdgeEndpointPi082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082F03AtanPositive_exact : atanP q11EdgeEndpointPi082F03AtanMagnitude = q11EdgeEndpointPi082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082F03AtanMagnitude q11EdgeEndpointPi082F03AtanReduced q11EdgeEndpointPi082F03AtanShifted q11EdgeEndpointPi082F03AtanPositive
    q11EdgeEndpointPi082F03AtanReduced_exact q11EdgeEndpointPi082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082F03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F03AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F03AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F03AtanShifted.lo = q11EdgeEndpointPi082F03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F03AtanShifted.hi = q11EdgeEndpointPi082F03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082F03AtanValue_exact : atanI q11EdgeEndpointPi082F03AtanArgument = q11EdgeEndpointPi082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082F03AtanArgument q11EdgeEndpointPi082F03AtanMagnitude q11EdgeEndpointPi082F03AtanPositive q11EdgeEndpointPi082F03AtanValue
    q11EdgeEndpointPi082F03AtanMagnitude_exact q11EdgeEndpointPi082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F03AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F03AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082F03AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082F03AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082F03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082F03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082F03AtanPositive.lo) = q11EdgeEndpointPi082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082F03AtanPositive.hi) = q11EdgeEndpointPi082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082F03 : EV := ⟨⟨((384705579157 : Rat) / 549755813888), ((96176394933 : Rat) / 137438953472)⟩, ⟨((2658400626329 : Rat) / 2199023255552), ((2658400627015 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082F03AtU_exact : edge q11EdgeEndpointPi082F03U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F03 := by
  refine q11Edge082_exact q11EdgeEndpointPi082F03U q11EdgeEndpointPi082Y q11EdgeEndpointPi082F03LogArgument q11EdgeEndpointPi082F03AtanArgument q11EdgeEndpointPi082F03LogValue q11EdgeEndpointPi082F03AtanValue q11EdgeEndpointPi082F03
    q11EdgeEndpointPi082F03LogArgument_exact q11EdgeEndpointPi082F03AtanArgument_exact q11EdgeEndpointPi082F03LogValue_exact q11EdgeEndpointPi082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F03U = N3.frac (16749) (5000) := by simp only [q11EdgeEndpointPi082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5000 ≤ (16749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpointPi082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082F03LogValue.lo = N3.frac (2658400626329) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082F03LogValue.hi = N3.frac (2658400627015) (1099511627776) := by simp only [q11EdgeEndpointPi082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2658400626329 : Int) * (2199023255552 : Int) = (2658400626329 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) = N3.frac (2658400626329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2658400627015 : Int) * (2199023255552 : Int) = (2658400627015 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) = N3.frac (2658400627015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082F03AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082F03AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2658400626329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (459377370777 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) - (1 : Rat)) = N3.frac (459377370777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16749 : Int) * (459377370777 : Int) * (10995116277760000 : Int) = (7694111583143973 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) - (1 : Rat))) = N3.frac (7694111583143973) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7694111583143973 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (7694111583143973 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.lo)) = N3.frac (7694111583143973) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2658400627015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (459377371463 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) - (1 : Rat)) = N3.frac (459377371463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (16749 : Int) * (459377371463 : Int) * (10995116277760000 : Int) = (7694111594633787 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) - (1 : Rat))) = N3.frac (7694111594633787) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7694111594633787 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (7694111594633787 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.hi)) = N3.frac (7694111594633787) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (769411158314 : Int) * 10995116277760000 ≤ (7694111583143973 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7694111583143973 : Int) * 1099511627776 < ((769411158314 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.lo))) = N3.frac (769411158314) 1099511627776 := root129_rdn_cert (769411158314 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt83 : ((769411159464 : Int)-1) * 10995116277760000 < (7694111594633787 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7694111594633787 : Int) * 1099511627776 ≤ (769411159464 : Int) * 10995116277760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.hi))) = N3.frac (769411159464) 1099511627776 := root129_rup_cert (769411159464 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082F03.g.lo = N3.frac (384705579157) (549755813888) := by simp only [q11EdgeEndpointPi082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (769411158314 : Int) * 549755813888 = (384705579157 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.lo))) = q11EdgeEndpointPi082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082F03.g.hi = N3.frac (96176394933) (137438953472) := by simp only [q11EdgeEndpointPi082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (769411159464 : Int) * 137438953472 = (96176394933 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F03AtanValue.hi))) = q11EdgeEndpointPi082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082F03.l.lo = N3.frac (2658400626329) (2199023255552) := by simp only [q11EdgeEndpointPi082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2658400626329 : Int) * 2199023255552 = (2658400626329 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.lo) = q11EdgeEndpointPi082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082F03.l.hi = N3.frac (2658400627015) (2199023255552) := by simp only [q11EdgeEndpointPi082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2658400627015 : Int) * 2199023255552 = (2658400627015 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F03LogValue.hi) = q11EdgeEndpointPi082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082F03.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082F03AtanValue.lo = q11EdgeEndpointPi082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082F03.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082F03AtanValue.hi = q11EdgeEndpointPi082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082F03_exact : edge (q11EdgeEndpointPi082X + frequencyEdge 3) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F03 := by
  rw [q11EdgeEndpointPi082F03U_exact]
  exact q11EdgeEndpointPi082F03AtU_exact

end Li2Lean.P0.Q11Data
end
