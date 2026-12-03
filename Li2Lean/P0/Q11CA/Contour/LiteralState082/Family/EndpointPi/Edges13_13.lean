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

def q11EdgeEndpointPi082F04U : Rat := ((21749 : Rat) / 5000)
def q11EdgeEndpointPi082F04LogArgument : Rat := ((473019001 : Rat) / 25000000)
def q11EdgeEndpointPi082F04AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F04U_exact : q11EdgeEndpointPi082X + frequencyEdge 4 = q11EdgeEndpointPi082F04U := by
  have hBridge1 : q11EdgeEndpointPi082X = N3.frac (-751) (5000) := by simp only [q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-751 : Int) * 2 + (9 : Int) * 5000) * (5000 : Int) = (21749 : Int) * 5000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082X + frequencyEdge 4) = N3.frac (21749) (5000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpointPi082F04U = N3.frac (21749) (5000) := by simp only [q11EdgeEndpointPi082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21749 : Int) * 5000 = (21749 : Int) * 5000 := by decide +kernel
  have hBridge12 : (q11EdgeEndpointPi082X + frequencyEdge 4) = q11EdgeEndpointPi082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpointPi082F04LogArgument_exact : q11EdgeEndpointPi082F04U ^ 2 + q11EdgeEndpointPi082Y ^ 2 = q11EdgeEndpointPi082F04LogArgument := by
  have hBridge1 : q11EdgeEndpointPi082F04U = N3.frac (21749) (5000) := by simp only [q11EdgeEndpointPi082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21749 : Int) * (21749 : Int) * (25000000 : Int) = (473019001 : Int) * 5000 * 5000 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04U * q11EdgeEndpointPi082F04U) = N3.frac (473019001) (25000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04U ^ 2) = (q11EdgeEndpointPi082F04U * q11EdgeEndpointPi082F04U) := pow_two q11EdgeEndpointPi082F04U
  have hBridge8 : (q11EdgeEndpointPi082F04U ^ 2) = N3.frac (473019001) (25000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((473019001 : Int) * 1 + (0 : Int) * 25000000) * (25000000 : Int) = (473019001 : Int) * 25000000 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpointPi082F04U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = N3.frac (473019001) (25000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpointPi082F04LogArgument = N3.frac (473019001) (25000000) := by simp only [q11EdgeEndpointPi082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (473019001 : Int) * 25000000 = (473019001 : Int) * 25000000 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpointPi082F04U ^ 2) + (q11EdgeEndpointPi082Y ^ 2)) = q11EdgeEndpointPi082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpointPi082F04AtanArgument_exact : q11EdgeEndpointPi082F04U / q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F04AtanArgument := by
  have hBridge1 : q11EdgeEndpointPi082F04U = N3.frac (21749) (5000) := by simp only [q11EdgeEndpointPi082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpointPi082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpointPi082F04U / q11EdgeEndpointPi082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpointPi082F04U / q11EdgeEndpointPi082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpointPi082F04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpointPi082F04U / q11EdgeEndpointPi082Y) = q11EdgeEndpointPi082F04AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpointPi082F04LogK : Int := 4
def q11EdgeEndpointPi082F04LogDown : Rat := ((325056182349 : Rat) / 274877906944)
def q11EdgeEndpointPi082F04LogUp : Rat := ((1300224729397 : Rat) / 1099511627776)
def q11EdgeEndpointPi082F04LogY : Rat := ((50178275405 : Rat) / 599934089293)
theorem q11EdgeEndpointPi082F04LogK_exact : logRed q11EdgeEndpointPi082F04LogArgument = q11EdgeEndpointPi082F04LogK := by
  have hBridge1 : q11EdgeEndpointPi082F04LogArgument = N3.frac (473019001) (25000000) := by simp only [q11EdgeEndpointPi082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12018999 : Int) * 473019001 + (227408596 : Int) * 25000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpointPi082F04LogArgument.num = (473019001 : Int) ∧ q11EdgeEndpointPi082F04LogArgument.den = (25000000 : Nat) := N3.canonical hInt2 (-12018999) (227408596) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 28 ≤ 473019001 := by decide +kernel
  have hInt6 : (473019001 : Nat) < 2 ^ (28 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 473019001 = 28 := N3.log2 hInt5 hInt6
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
  have hInt21 : (473019001 : Int) * 1 * (400000000 : Int) = (473019001 : Int) * 25000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F04LogArgument / pow2z (4 : Int)) = N3.frac (473019001) (400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (473019001 : Int) * 3 ≤ (4 : Int) * 400000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpointPi082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 400000000 ≤ (473019001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpointPi082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (28 : Int) - 24 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpointPi082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpointPi082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 473019001 : Int) - (Nat.log2 25000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpointPi082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeEndpointPi082F04LogDown_exact : rdn (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK) = q11EdgeEndpointPi082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeEndpointPi082F04LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogArgument = N3.frac (473019001) (25000000) := by simp only [q11EdgeEndpointPi082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (473019001 : Int) * 1 * (400000000 : Int) = (473019001 : Int) * 25000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK) = N3.frac (473019001) (400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400000000 : Nat) := by decide +kernel
  have hInt17 : (1300224729396 : Int) * 400000000 ≤ (473019001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (473019001 : Int) * 1099511627776 < ((1300224729396 : Int)+1) * 400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK)) = N3.frac (1300224729396) 1099511627776 := root129_rdn_cert (1300224729396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F04LogDown = N3.frac (325056182349) (274877906944) := by simp only [q11EdgeEndpointPi082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1300224729396 : Int) * 274877906944 = (325056182349 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK)) = q11EdgeEndpointPi082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F04LogUp_exact : rup (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK) = q11EdgeEndpointPi082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpointPi082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeEndpointPi082F04LogK]
  have hBridge8 : pow2z q11EdgeEndpointPi082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogArgument = N3.frac (473019001) (25000000) := by simp only [q11EdgeEndpointPi082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (473019001 : Int) * 1 * (400000000 : Int) = (473019001 : Int) * 25000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK) = N3.frac (473019001) (400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400000000 : Nat) := by decide +kernel
  have hInt17 : ((1300224729397 : Int)-1) * 400000000 < (473019001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (473019001 : Int) * 1099511627776 ≤ (1300224729397 : Int) * 400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK)) = N3.frac (1300224729397) 1099511627776 := root129_rup_cert (1300224729397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpointPi082F04LogUp = N3.frac (1300224729397) (1099511627776) := by simp only [q11EdgeEndpointPi082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1300224729397 : Int) * 1099511627776 = (1300224729397 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpointPi082F04LogArgument / pow2z q11EdgeEndpointPi082F04LogK)) = q11EdgeEndpointPi082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpointPi082F04LogY_exact : logCoordinate q11EdgeEndpointPi082F04LogDown = q11EdgeEndpointPi082F04LogY := by
  have hBridge1 : q11EdgeEndpointPi082F04LogDown = N3.frac (325056182349) (274877906944) := by simp only [q11EdgeEndpointPi082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((325056182349 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (50178275405 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpointPi082F04LogDown - (1 : Rat)) = N3.frac (50178275405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((325056182349 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (599934089293 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpointPi082F04LogDown + (1 : Rat)) = N3.frac (599934089293) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50178275405 : Int) * 274877906944 * (599934089293 : Int) = (50178275405 : Int) * 274877906944 * (599934089293 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpointPi082F04LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F04LogDown + (1 : Rat))) = N3.frac (50178275405) (599934089293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpointPi082F04LogDown = ((q11EdgeEndpointPi082F04LogDown - (1 : Rat)) / (q11EdgeEndpointPi082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpointPi082F04LogDown = N3.frac (50178275405) (599934089293) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50178275405 : Int) * 599934089293 = (50178275405 : Int) * 599934089293 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpointPi082F04LogDown = q11EdgeEndpointPi082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpointPi082F04LogH0 : Rat := ((599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476 : Rat) / 597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651)
def q11EdgeEndpointPi082F04LogH1 : Rat := ((556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513 : Rat) / 1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499)
def q11EdgeEndpointPi082F04LogH2 : Rat := ((4639091636387584616074930602722872353165877572945049175784190415978274976 : Rat) / 23079502286513360388687843867805529296561593030903075390279884040617139255)
def q11EdgeEndpointPi082F04LogH3 : Rat := ((1842134616224731551551433979530831551313249786857 : Rat) / 12824763190666299896500148162186984664997520737299)
def q11EdgeEndpointPi082F04LogH4 : Rat := ((3981790760357614520864564 : Rat) / 35632170238086308426745051)
def q11EdgeEndpointPi082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F04LogP1 : Rat := ((2517859322620027914025 : Rat) / 359920911495821297239849)
def q11EdgeEndpointPi082F04LogP2 : Rat := ((6339615568504585810840556196270192791700625 : Rat) / 129543062531982827237375233961484693585833542801)
def q11EdgeEndpointPi082F04LogP3 : Rat := ((15962260160986339600234135903385849841564819011398979851038765625 : Rat) / 46625257144471435128662310844051574336488066729097122000565422304277049)
def q11EdgeEndpointPi082F04LogP4 : Rat := ((40190725556425722747847993295808377072250890027061057152692499586331977329879625390625 : Rat) / 16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601)
def q11EdgeEndpointPi082F04LogP5 : Rat := ((101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625 : Rat) / 6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249)
def q11EdgeEndpointPi082F04LogP6 : Rat := ((254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625 : Rat) / 2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401)
theorem q11EdgeEndpointPi082F04LogH6_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 6 0 = q11EdgeEndpointPi082F04LogH6 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpointPi082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpointPi082F04LogH5_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 5 1 = q11EdgeEndpointPi082F04LogH5 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2517859322620027914025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 359920911495821297239849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH6)) = q11EdgeEndpointPi082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 5 0 q11EdgeEndpointPi082F04LogH6 q11EdgeEndpointPi082F04LogH5 q11EdgeEndpointPi082F04LogH6_exact hBridge32
theorem q11EdgeEndpointPi082F04LogH4_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 4 2 = q11EdgeEndpointPi082F04LogH4 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH4 = N3.frac (3981790760357614520864564) (35632170238086308426745051) := by simp only [q11EdgeEndpointPi082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3959130026454034269638339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2517859322620027914025 : Int) * (1 : Int) * (3959130026454034269638339 : Int) = (2517859322620027914025 : Int) * 359920911495821297239849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH5) = N3.frac (2517859322620027914025) (3959130026454034269638339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3959130026454034269638339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35632170238086308426745051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3959130026454034269638339 + (2517859322620027914025 : Int) * 9) * (35632170238086308426745051 : Int) = (3981790760357614520864564 : Int) * 9 * 3959130026454034269638339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH5)) = N3.frac (3981790760357614520864564) (35632170238086308426745051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35632170238086308426745051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35632170238086308426745051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3981790760357614520864564 : Int) * 35632170238086308426745051 = (3981790760357614520864564 : Int) * 35632170238086308426745051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH5)) = q11EdgeEndpointPi082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 4 1 q11EdgeEndpointPi082F04LogH5 q11EdgeEndpointPi082F04LogH4 q11EdgeEndpointPi082F04LogH5_exact hBridge32
theorem q11EdgeEndpointPi082F04LogH3_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 3 3 = q11EdgeEndpointPi082F04LogH3 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH3 = N3.frac (1842134616224731551551433979530831551313249786857) (12824763190666299896500148162186984664997520737299) := by simp only [q11EdgeEndpointPi082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F04LogH4 = N3.frac (3981790760357614520864564) (35632170238086308426745051) := by simp only [q11EdgeEndpointPi082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35632170238086308426745051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12824763190666299896500148162186984664997520737299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2517859322620027914025 : Int) * (3981790760357614520864564 : Int) * (12824763190666299896500148162186984664997520737299 : Int) = (10025588986688709194269956361262313456461110100 : Int) * 359920911495821297239849 * 35632170238086308426745051 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH4) = N3.frac (10025588986688709194269956361262313456461110100) (12824763190666299896500148162186984664997520737299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12824763190666299896500148162186984664997520737299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12824763190666299896500148162186984664997520737299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12824763190666299896500148162186984664997520737299 + (10025588986688709194269956361262313456461110100 : Int) * 7) * (12824763190666299896500148162186984664997520737299 : Int) = (1842134616224731551551433979530831551313249786857 : Int) * 7 * 12824763190666299896500148162186984664997520737299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH4)) = N3.frac (1842134616224731551551433979530831551313249786857) (12824763190666299896500148162186984664997520737299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12824763190666299896500148162186984664997520737299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12824763190666299896500148162186984664997520737299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1842134616224731551551433979530831551313249786857 : Int) * 12824763190666299896500148162186984664997520737299 = (1842134616224731551551433979530831551313249786857 : Int) * 12824763190666299896500148162186984664997520737299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH4)) = q11EdgeEndpointPi082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 3 2 q11EdgeEndpointPi082F04LogH4 q11EdgeEndpointPi082F04LogH3 q11EdgeEndpointPi082F04LogH4_exact hBridge32
theorem q11EdgeEndpointPi082F04LogH2_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 2 4 = q11EdgeEndpointPi082F04LogH2 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH2 = N3.frac (4639091636387584616074930602722872353165877572945049175784190415978274976) (23079502286513360388687843867805529296561593030903075390279884040617139255) := by simp only [q11EdgeEndpointPi082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F04LogH3 = N3.frac (1842134616224731551551433979530831551313249786857) (12824763190666299896500148162186984664997520737299) := by simp only [q11EdgeEndpointPi082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12824763190666299896500148162186984664997520737299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4615900457302672077737568773561105859312318606180615078055976808123427851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2517859322620027914025 : Int) * (1842134616224731551551433979530831551313249786857 : Int) * (4615900457302672077737568773561105859312318606180615078055976808123427851 : Int) = (4638235816982507667472365832353298770711793352886819545642721570969425 : Int) * 359920911495821297239849 * 12824763190666299896500148162186984664997520737299 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH3) = N3.frac (4638235816982507667472365832353298770711793352886819545642721570969425) (4615900457302672077737568773561105859312318606180615078055976808123427851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4615900457302672077737568773561105859312318606180615078055976808123427851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23079502286513360388687843867805529296561593030903075390279884040617139255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4615900457302672077737568773561105859312318606180615078055976808123427851 + (4638235816982507667472365832353298770711793352886819545642721570969425 : Int) * 5) * (23079502286513360388687843867805529296561593030903075390279884040617139255 : Int) = (4639091636387584616074930602722872353165877572945049175784190415978274976 : Int) * 5 * 4615900457302672077737568773561105859312318606180615078055976808123427851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH3)) = N3.frac (4639091636387584616074930602722872353165877572945049175784190415978274976) (23079502286513360388687843867805529296561593030903075390279884040617139255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23079502286513360388687843867805529296561593030903075390279884040617139255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23079502286513360388687843867805529296561593030903075390279884040617139255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4639091636387584616074930602722872353165877572945049175784190415978274976 : Int) * 23079502286513360388687843867805529296561593030903075390279884040617139255 = (4639091636387584616074930602722872353165877572945049175784190415978274976 : Int) * 23079502286513360388687843867805529296561593030903075390279884040617139255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH3)) = q11EdgeEndpointPi082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 2 3 q11EdgeEndpointPi082F04LogH3 q11EdgeEndpointPi082F04LogH2 q11EdgeEndpointPi082F04LogH3_exact hBridge32
theorem q11EdgeEndpointPi082F04LogH1_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 1 5 = q11EdgeEndpointPi082F04LogH1 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH1 = N3.frac (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513) (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499) := by simp only [q11EdgeEndpointPi082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F04LogH2 = N3.frac (4639091636387584616074930602722872353165877572945049175784190415978274976) (23079502286513360388687843867805529296561593030903075390279884040617139255) := by simp only [q11EdgeEndpointPi082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23079502286513360388687843867805529296561593030903075390279884040617139255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2517859322620027914025 : Int) * (4639091636387584616074930602722872353165877572945049175784190415978274976 : Int) * (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) = (2336116025033416128185654588896396488347535917928041847471657823101294904998666627017427387680 : Int) * 359920911495821297239849 * 23079502286513360388687843867805529296561593030903075390279884040617139255 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH2) = N3.frac (2336116025033416128185654588896396488347535917928041847471657823101294904998666627017427387680) (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 + (2336116025033416128185654588896396488347535917928041847471657823101294904998666627017427387680 : Int) * 3) * (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) = (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513 : Int) * 3 * 1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH2)) = N3.frac (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513) (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513 : Int) * 1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 = (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513 : Int) * 1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH2)) = q11EdgeEndpointPi082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 1 4 q11EdgeEndpointPi082F04LogH2 q11EdgeEndpointPi082F04LogH1 q11EdgeEndpointPi082F04LogH2_exact hBridge32
theorem q11EdgeEndpointPi082F04LogH0_exact : hsum (q11EdgeEndpointPi082F04LogY ^ 2) 0 6 = q11EdgeEndpointPi082F04LogH0 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge8 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpointPi082F04LogH0 = N3.frac (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476) (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651) := by simp only [q11EdgeEndpointPi082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpointPi082F04LogH1 = N3.frac (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513) (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499) := by simp only [q11EdgeEndpointPi082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2517859322620027914025 : Int) * (556122482680485446002649545201689964874405034233650784540187781625748414250671458500463691932513 : Int) * (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) = (1400238177535655290581884375744530020347392051474779628435974499995648309070975789062024055924460909340352256466194825 : Int) * 359920911495821297239849 * 1661359099966356089623391671838380705158172494947168228078148371407941358037018375620338793634499 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH1) = N3.frac (1400238177535655290581884375744530020347392051474779628435974499995648309070975789062024055924460909340352256466194825) (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 + (1400238177535655290581884375744530020347392051474779628435974499995648309070975789062024055924460909340352256466194825 : Int) * 1) * (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) = (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476 : Int) * 1 * 597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH1)) = N3.frac (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476) (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476 : Int) * 597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 = (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476 : Int) * 597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpointPi082F04LogY ^ 2) * q11EdgeEndpointPi082F04LogH1)) = q11EdgeEndpointPi082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 0 5 q11EdgeEndpointPi082F04LogH1 q11EdgeEndpointPi082F04LogH0 q11EdgeEndpointPi082F04LogH1_exact hBridge32
theorem q11EdgeEndpointPi082F04LogP0_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F04LogP0 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F04LogP1_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F04LogP1 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP1 = N3.frac (2517859322620027914025) (359920911495821297239849) := by simp only [q11EdgeEndpointPi082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge10 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2517859322620027914025 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 1 * 359920911495821297239849 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogP0 * (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2517859322620027914025 : Int) * 359920911495821297239849 = (2517859322620027914025 : Int) * 359920911495821297239849 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04LogP0 * (q11EdgeEndpointPi082F04LogY ^ 2)) = q11EdgeEndpointPi082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 0 q11EdgeEndpointPi082F04LogP0 q11EdgeEndpointPi082F04LogP1 q11EdgeEndpointPi082F04LogP0_exact hBridge19
theorem q11EdgeEndpointPi082F04LogP2_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F04LogP2 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP2 = N3.frac (6339615568504585810840556196270192791700625) (129543062531982827237375233961484693585833542801) := by simp only [q11EdgeEndpointPi082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04LogP1 = N3.frac (2517859322620027914025) (359920911495821297239849) := by simp only [q11EdgeEndpointPi082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge10 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge9.trans hBridge8
  have hInt11 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129543062531982827237375233961484693585833542801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2517859322620027914025 : Int) * (2517859322620027914025 : Int) * (129543062531982827237375233961484693585833542801 : Int) = (6339615568504585810840556196270192791700625 : Int) * 359920911495821297239849 * 359920911495821297239849 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogP1 * (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (6339615568504585810840556196270192791700625) (129543062531982827237375233961484693585833542801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129543062531982827237375233961484693585833542801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (129543062531982827237375233961484693585833542801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6339615568504585810840556196270192791700625 : Int) * 129543062531982827237375233961484693585833542801 = (6339615568504585810840556196270192791700625 : Int) * 129543062531982827237375233961484693585833542801 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04LogP1 * (q11EdgeEndpointPi082F04LogY ^ 2)) = q11EdgeEndpointPi082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 1 q11EdgeEndpointPi082F04LogP1 q11EdgeEndpointPi082F04LogP2 q11EdgeEndpointPi082F04LogP1_exact hBridge19
theorem q11EdgeEndpointPi082F04LogP3_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F04LogP3 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP3 = N3.frac (15962260160986339600234135903385849841564819011398979851038765625) (46625257144471435128662310844051574336488066729097122000565422304277049) := by simp only [q11EdgeEndpointPi082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04LogP2 = N3.frac (6339615568504585810840556196270192791700625) (129543062531982827237375233961484693585833542801) := by simp only [q11EdgeEndpointPi082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge10 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge9.trans hBridge8
  have hInt11 : (129543062531982827237375233961484693585833542801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46625257144471435128662310844051574336488066729097122000565422304277049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6339615568504585810840556196270192791700625 : Int) * (2517859322620027914025 : Int) * (46625257144471435128662310844051574336488066729097122000565422304277049 : Int) = (15962260160986339600234135903385849841564819011398979851038765625 : Int) * 129543062531982827237375233961484693585833542801 * 359920911495821297239849 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogP2 * (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (15962260160986339600234135903385849841564819011398979851038765625) (46625257144471435128662310844051574336488066729097122000565422304277049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46625257144471435128662310844051574336488066729097122000565422304277049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46625257144471435128662310844051574336488066729097122000565422304277049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15962260160986339600234135903385849841564819011398979851038765625 : Int) * 46625257144471435128662310844051574336488066729097122000565422304277049 = (15962260160986339600234135903385849841564819011398979851038765625 : Int) * 46625257144471435128662310844051574336488066729097122000565422304277049 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04LogP2 * (q11EdgeEndpointPi082F04LogY ^ 2)) = q11EdgeEndpointPi082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 2 q11EdgeEndpointPi082F04LogP2 q11EdgeEndpointPi082F04LogP3 q11EdgeEndpointPi082F04LogP2_exact hBridge19
theorem q11EdgeEndpointPi082F04LogP4_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F04LogP4 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP4 = N3.frac (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625) (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601) := by simp only [q11EdgeEndpointPi082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04LogP3 = N3.frac (15962260160986339600234135903385849841564819011398979851038765625) (46625257144471435128662310844051574336488066729097122000565422304277049) := by simp only [q11EdgeEndpointPi082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge10 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge9.trans hBridge8
  have hInt11 : (46625257144471435128662310844051574336488066729097122000565422304277049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15962260160986339600234135903385849841564819011398979851038765625 : Int) * (2517859322620027914025 : Int) * (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 : Int) = (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625 : Int) * 46625257144471435128662310844051574336488066729097122000565422304277049 * 359920911495821297239849 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogP3 * (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625) (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625 : Int) * 16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 = (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625 : Int) * 16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04LogP3 * (q11EdgeEndpointPi082F04LogY ^ 2)) = q11EdgeEndpointPi082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 3 q11EdgeEndpointPi082F04LogP3 q11EdgeEndpointPi082F04LogP4 q11EdgeEndpointPi082F04LogP3_exact hBridge19
theorem q11EdgeEndpointPi082F04LogP5_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F04LogP5 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP5 = N3.frac (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625) (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249) := by simp only [q11EdgeEndpointPi082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04LogP4 = N3.frac (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625) (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601) := by simp only [q11EdgeEndpointPi082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge10 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge9.trans hBridge8
  have hInt11 : (16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40190725556425722747847993295808377072250890027061057152692499586331977329879625390625 : Int) * (2517859322620027914025 : Int) * (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 : Int) = (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625 : Int) * 16781405050165213026498905776145259648062348433809780081597458297049912707444630056771098925601 * 359920911495821297239849 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogP4 * (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625) (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625 : Int) * 6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 = (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625 : Int) * 6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04LogP4 * (q11EdgeEndpointPi082F04LogY ^ 2)) = q11EdgeEndpointPi082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 4 q11EdgeEndpointPi082F04LogP4 q11EdgeEndpointPi082F04LogP5 q11EdgeEndpointPi082F04LogP4_exact hBridge19
theorem q11EdgeEndpointPi082F04LogP6_exact : (q11EdgeEndpointPi082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F04LogP6 := by
  have hBridge1 : q11EdgeEndpointPi082F04LogP6 = N3.frac (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625) (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401) := by simp only [q11EdgeEndpointPi082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04LogP5 = N3.frac (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625) (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249) := by simp only [q11EdgeEndpointPi082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge10 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge9.trans hBridge8
  have hInt11 : (6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (101194593025109514751158423669045808078040223789660871070009930550622349337506675232651901091547644541015625 : Int) * (2517859322620027914025 : Int) * (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 : Int) = (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625 : Int) * 6039978601836042194486822514410422931064010183702940766323801546401972741671715499522138187174750118404285630703474249 * 359920911495821297239849 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04LogP5 * (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625) (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625 : Int) * 2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 = (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625 : Int) * 2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04LogP5 * (q11EdgeEndpointPi082F04LogY ^ 2)) = q11EdgeEndpointPi082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04LogY ^ 2) 5 q11EdgeEndpointPi082F04LogP5 q11EdgeEndpointPi082F04LogP6 q11EdgeEndpointPi082F04LogP5_exact hBridge19
def q11EdgeEndpointPi082F04LogPositive : QI := ⟨((3232849766285 : Rat) / 1099511627776), ((1616424883143 : Rat) / 549755813888)⟩
theorem q11EdgeEndpointPi082F04LogPositive_exact : logPos q11EdgeEndpointPi082F04LogArgument q11EdgeEndpointPi082F04LogK = q11EdgeEndpointPi082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpointPi082F04LogArgument q11EdgeEndpointPi082F04LogK q11EdgeEndpointPi082F04LogDown q11EdgeEndpointPi082F04LogUp q11EdgeEndpointPi082F04LogY q11EdgeEndpointPi082F04LogH0 q11EdgeEndpointPi082F04LogP6 q11EdgeEndpointPi082F04LogPositive
    q11EdgeEndpointPi082F04LogDown_exact q11EdgeEndpointPi082F04LogUp_exact q11EdgeEndpointPi082F04LogY_exact q11EdgeEndpointPi082F04LogH0_exact q11EdgeEndpointPi082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04LogDown = N3.frac (325056182349) (274877906944) := by simp only [q11EdgeEndpointPi082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F04LogUp = N3.frac (1300224729397) (1099511627776) := by simp only [q11EdgeEndpointPi082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F04LogY = N3.frac (50178275405) (599934089293) := by simp only [q11EdgeEndpointPi082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F04LogH0 = N3.frac (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476) (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651) := by simp only [q11EdgeEndpointPi082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpointPi082F04LogP6 = N3.frac (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625) (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401) := by simp only [q11EdgeEndpointPi082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (325056182349 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpointPi082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (599934089293 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 599934089293 ≤ (50178275405 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpointPi082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50178275405 : Int) * (599358119759303832544777313302376400195684400238065915494492327593790949734570810241753704586224722631364629696110145476 : Int) * (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) = (30074756799505320020503838021282613049991547727607919072226092774660723243777805765784712018906595701416350679867256336909342817780 : Int) * 599934089293 * 597957881581768177254195428926631870175337008186591135866056353093795301425499834452691680530300261722024277439643950651 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0) = N3.frac (30074756799505320020503838021282613049991547727607919072226092774660723243777805765784712018906595701416350679867256336909342817780) (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (30074756799505320020503838021282613049991547727607919072226092774660723243777805765784712018906595701416350679867256336909342817780 : Int) * (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) = (60149513599010640041007676042565226099983095455215838144452185549321446487555611531569424037813191402832701359734512673818685635560 : Int) * 1 * 358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) = N3.frac (60149513599010640041007676042565226099983095455215838144452185549321446487555611531569424037813191402832701359734512673818685635560) (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1304205478024357465427960071534538829438296991902666632703053478885047337273527602671806050836581372215041432428720662915674383234042606230730005349170493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50178275405 : Int) * (254793749447011644211068214212273155094142140304561565808612228521159802156319201397038212483389502017481509357574346523681640625 : Int) * (1304205478024357465427960071534538829438296991902666632703053478885047337273527602671806050836581372215041432428720662915674383234042606230730005349170493 : Int) = (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * 599934089293 * 2173914603788084604937412186770865522053095725889164442891872905588014645949280790758110728301113305836527041920797135488129967783878548148401 := by decide +kernel
  have hBridge31 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) = N3.frac (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125) (1304205478024357465427960071534538829438296991902666632703053478885047337273527602671806050836581372215041432428720662915674383234042606230730005349170493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (599934089293 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (50178275405 : Int) * (50178275405 : Int) * (359920911495821297239849 : Int) = (2517859322620027914025 : Int) * 599934089293 * 599934089293 := by decide +kernel
  have hBridge36 : (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) = N3.frac (2517859322620027914025) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpointPi082F04LogY ^ 2) = (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogY) := pow_two q11EdgeEndpointPi082F04LogY
  have hBridge38 : (q11EdgeEndpointPi082F04LogY ^ 2) = N3.frac (2517859322620027914025) (359920911495821297239849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 359920911495821297239849 - (2517859322620027914025 : Int) * 1) * (359920911495821297239849 : Int) = (357403052173201269325824 : Int) * 1 * 359920911495821297239849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2)) = N3.frac (357403052173201269325824) (359920911495821297239849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1304205478024357465427960071534538829438296991902666632703053478885047337273527602671806050836581372215041432428720662915674383234042606230730005349170493 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (359920911495821297239849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1295081790523655346408322499166129572363040138512526128508047195582960102893116325539470238811688203775660500562770727645386700677101242262561518222573568 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (357403052173201269325824 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * 359920911495821297239849 * (1295081790523655346408322499166129572363040138512526128508047195582960102893116325539470238811688203775660500562770727645386700677101242262561518222573568 : Int) = (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * 1304205478024357465427960071534538829438296991902666632703053478885047337273527602671806050836581372215041432428720662915674383234042606230730005349170493 * (357403052173201269325824 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))) = N3.frac (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125) (1295081790523655346408322499166129572363040138512526128508047195582960102893116325539470238811688203775660500562770727645386700677101242262561518222573568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1295081790523655346408322499166129572363040138512526128508047195582960102893116325539470238811688203775660500562770727645386700677101242262561518222573568 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * (647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 : Int) = (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * 1 * 1295081790523655346408322499166129572363040138512526128508047195582960102893116325539470238811688203775660500562770727645386700677101242262561518222573568 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2)))) = N3.frac (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125) (647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeEndpointPi082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeEndpointPi082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeEndpointPi082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpointPi082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1300224729397 : Int) * 274877906944 - (325056182349 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeEndpointPi082F04LogUp - q11EdgeEndpointPi082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1300224729396 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (325056182349 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1300224729396 : Int) = (1 : Int) * 1099511627776 * (325056182349 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpointPi082F04LogUp - q11EdgeEndpointPi082F04LogDown) / q11EdgeEndpointPi082F04LogDown) = N3.frac (1) (1300224729396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((60149513599010640041007676042565226099983095455215838144452185549321446487555611531569424037813191402832701359734512673818685635560 : Int) * 647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 - (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * 358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743) * (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) = (3582936624502891263974120199602476664331283775539461581239998176872003321369685194451994052890419153582648030058573420852746352612943438434205650644622115 : Int) * 358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 * 647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) = N3.frac (3582936624502891263974120199602476664331283775539461581239998176872003321369685194451994052890419153582648030058573420852746352612943438434205650644622115) (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpointPi082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3582936624502891263974120199602476664331283775539461581239998176872003321369685194451994052890419153582648030058573420852746352612943438434205650644622115 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872) * (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 : Int) = (29959663332194671488566551806823933306450593604780711293404862076925378299388195023664121112126638704609470433871748279347535727888635924734756585856485161084993222673023 : Int) * 21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogK : Rat) * L2.lo)) = N3.frac (29959663332194671488566551806823933306450593604780711293404862076925378299388195023664121112126638704609470433871748279347535727888635924734756585856485161084993222673023) (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((60149513599010640041007676042565226099983095455215838144452185549321446487555611531569424037813191402832701359734512673818685635560 : Int) * 647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 + (12785110931224716737464854801984977507402143018418440826922575923585552422615097748790244177300427420118990301039450182628201717823486328125 : Int) * 358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743) * (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) = (3582936624503735081295581030907149344748214784054950122679213793966580211380641840911886649341839309698349858268301274212614956324996899747582000742278365 : Int) * 358735317122329629733644332016542399547510216235781838509948947024742927169669667869697848451463386808042182806189159307984319479743 * 647540895261827673204161249583064786181520069256263064254023597791480051446558162769735119405844101887830250281385363822693350338550621131280759111286784 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) = N3.frac (3582936624503735081295581030907149344748214784054950122679213793966580211380641840911886649341839309698349858268301274212614956324996899747582000742278365) (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1300224729396 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3582936624503735081295581030907149344748214784054950122679213793966580211380641840911886649341839309698349858268301274212614956324996899747582000742278365 : Int) * 1300224729396 + (1 : Int) * 21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872) * (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) = (3582936624520169816815160706544885788448554147650191952833438553661417375093718186245231087385823675015689586158241956931986006411583850615275994550117597 : Int) * 21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 * 1300224729396 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogUp - q11EdgeEndpointPi082F04LogDown) / q11EdgeEndpointPi082F04LogDown)) = N3.frac (3582936624520169816815160706544885788448554147650191952833438553661417375093718186245231087385823675015689586158241956931986006411583850615275994550117597) (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpointPi082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((3582936624520169816815160706544885788448554147650191952833438553661417375093718186245231087385823675015689586158241956931986006411583850615275994550117597 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872) * (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 : Int) = (29959663332202910544641893939924905661806914776090990626218793077602125038873727835163579616463162809165862432096597960023248907875486320035462431760923258080026992377217 : Int) * 21368849543640313215737321236241137943990162285456681120382778727118841697736419371401258940392855362298398259285717006148880561172170497332265050672463872 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogUp - q11EdgeEndpointPi082F04LogDown) / q11EdgeEndpointPi082F04LogDown)) + ((q11EdgeEndpointPi082F04LogK : Rat) * L2.hi)) = N3.frac (29959663332202910544641893939924905661806914776090990626218793077602125038873727835163579616463162809165862432096597960023248907875486320035462431760923258080026992377217) (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3232849766285 : Int) * 10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 ≤ (29959663332194671488566551806823933306450593604780711293404862076925378299388195023664121112126638704609470433871748279347535727888635924734756585856485161084993222673023 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (29959663332194671488566551806823933306450593604780711293404862076925378299388195023664121112126638704609470433871748279347535727888635924734756585856485161084993222673023 : Int) * 1099511627776 < ((3232849766285 : Int)+1) * 10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogK : Rat) * L2.lo))) = N3.frac (3232849766285) 1099511627776 := root129_rdn_cert (3232849766285 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3232849766286 : Int)-1) * 10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 < (29959663332202910544641893939924905661806914776090990626218793077602125038873727835163579616463162809165862432096597960023248907875486320035462431760923258080026992377217 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (29959663332202910544641893939924905661806914776090990626218793077602125038873727835163579616463162809165862432096597960023248907875486320035462431760923258080026992377217 : Int) * 1099511627776 ≤ (3232849766286 : Int) * 10189461490459591491573963754768914196009713309028950271788968432959957932346543966007832975574901276730727319376810553621711998544774292627460980736000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogUp - q11EdgeEndpointPi082F04LogDown) / q11EdgeEndpointPi082F04LogDown)) + ((q11EdgeEndpointPi082F04LogK : Rat) * L2.hi))) = N3.frac (3232849766286) 1099511627776 := root129_rup_cert (3232849766286 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpointPi082F04LogPositive.lo = N3.frac (3232849766285) (1099511627776) := by simp only [q11EdgeEndpointPi082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpointPi082F04LogPositive.hi = N3.frac (1616424883143) (549755813888) := by simp only [q11EdgeEndpointPi082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3232849766285 : Int) * 1099511627776 = (3232849766285 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) - ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogK : Rat) * L2.lo))) = q11EdgeEndpointPi082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3232849766286 : Int) * 549755813888 = (1616424883143 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogH0)) + ((2 : Rat) * ((q11EdgeEndpointPi082F04LogY * q11EdgeEndpointPi082F04LogP6) / ((1 : Rat) - (q11EdgeEndpointPi082F04LogY ^ 2))))) + ((q11EdgeEndpointPi082F04LogUp - q11EdgeEndpointPi082F04LogDown) / q11EdgeEndpointPi082F04LogDown)) + ((q11EdgeEndpointPi082F04LogK : Rat) * L2.hi))) = q11EdgeEndpointPi082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpointPi082F04LogValue : QI := ⟨((3232849766285 : Rat) / 1099511627776), ((1616424883143 : Rat) / 549755813888)⟩
theorem q11EdgeEndpointPi082F04LogValue_exact : logI q11EdgeEndpointPi082F04LogArgument = q11EdgeEndpointPi082F04LogValue := by
  refine q11LogI082_exact q11EdgeEndpointPi082F04LogArgument q11EdgeEndpointPi082F04LogK q11EdgeEndpointPi082F04LogPositive q11EdgeEndpointPi082F04LogValue q11EdgeEndpointPi082F04LogK_exact q11EdgeEndpointPi082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04LogArgument = N3.frac (473019001) (25000000) := by simp only [q11EdgeEndpointPi082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 < (473019001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpointPi082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F04LogPositive.lo = N3.frac (3232849766285) (1099511627776) := by simp only [q11EdgeEndpointPi082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F04LogPositive.hi = N3.frac (1616424883143) (549755813888) := by simp only [q11EdgeEndpointPi082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F04LogValue.lo = N3.frac (3232849766285) (1099511627776) := by simp only [q11EdgeEndpointPi082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F04LogValue.hi = N3.frac (1616424883143) (549755813888) := by simp only [q11EdgeEndpointPi082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3232849766285 : Int) * 1099511627776 = (3232849766285 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F04LogPositive.lo = q11EdgeEndpointPi082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1616424883143 : Int) * 549755813888 = (1616424883143 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F04LogPositive.hi = q11EdgeEndpointPi082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpointPi082F04AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanIndex : Nat := 0
theorem q11EdgeEndpointPi082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpointPi082F04AtanArgument = q11EdgeEndpointPi082F04AtanMagnitude := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpointPi082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F04AtanArgument = q11EdgeEndpointPi082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F04AtanReduced_exact : q11AtanPArg082 q11EdgeEndpointPi082F04AtanMagnitude = q11EdgeEndpointPi082F04AtanReduced := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpointPi082F04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpointPi082F04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpointPi082F04AtanMagnitude = q11EdgeEndpointPi082F04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpointPi082F04AtanIndex_exact : atIdx q11EdgeEndpointPi082F04AtanReduced = q11EdgeEndpointPi082F04AtanIndex := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpointPi082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpointPi082F04AtanIndex]
theorem q11EdgeEndpointPi082F04AtanRatio_exact : (q11EdgeEndpointPi082F04AtanReduced - (q11EdgeEndpointPi082F04AtanIndex : Rat) / 4) / (1 + q11EdgeEndpointPi082F04AtanReduced * ((q11EdgeEndpointPi082F04AtanIndex : Rat) / 4)) = q11EdgeEndpointPi082F04AtanRatio := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpointPi082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpointPi082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpointPi082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F04AtanReduced - ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpointPi082F04AtanReduced * ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpointPi082F04AtanReduced * ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F04AtanReduced - ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F04AtanReduced * ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpointPi082F04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F04AtanReduced - ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpointPi082F04AtanReduced * ((q11EdgeEndpointPi082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpointPi082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpointPi082F04AtanDown_exact : rdn q11EdgeEndpointPi082F04AtanRatio = q11EdgeEndpointPi082F04AtanDown := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpointPi082F04AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpointPi082F04AtanRatio) = q11EdgeEndpointPi082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpointPi082F04AtanUp_exact : rup q11EdgeEndpointPi082F04AtanRatio = q11EdgeEndpointPi082F04AtanUp := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpointPi082F04AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpointPi082F04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpointPi082F04AtanRatio) = q11EdgeEndpointPi082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpointPi082F04AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpointPi082F04AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpointPi082F04AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpointPi082F04AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpointPi082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpointPi082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082F04AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpointPi082F04AtanH6_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 6 0 = q11EdgeEndpointPi082F04AtanH6 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpointPi082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpointPi082F04AtanH5_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 5 1 = q11EdgeEndpointPi082F04AtanH5 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH6)) = q11EdgeEndpointPi082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F04AtanDown ^ 2) 5 0 q11EdgeEndpointPi082F04AtanH6 q11EdgeEndpointPi082F04AtanH5 q11EdgeEndpointPi082F04AtanH6_exact hBridge33
theorem q11EdgeEndpointPi082F04AtanH4_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 4 2 = q11EdgeEndpointPi082F04AtanH4 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpointPi082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH5)) = q11EdgeEndpointPi082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F04AtanDown ^ 2) 4 1 q11EdgeEndpointPi082F04AtanH5 q11EdgeEndpointPi082F04AtanH4 q11EdgeEndpointPi082F04AtanH5_exact hBridge33
theorem q11EdgeEndpointPi082F04AtanH3_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 3 3 = q11EdgeEndpointPi082F04AtanH3 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpointPi082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH4)) = q11EdgeEndpointPi082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F04AtanDown ^ 2) 3 2 q11EdgeEndpointPi082F04AtanH4 q11EdgeEndpointPi082F04AtanH3 q11EdgeEndpointPi082F04AtanH4_exact hBridge33
theorem q11EdgeEndpointPi082F04AtanH2_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 2 4 = q11EdgeEndpointPi082F04AtanH2 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpointPi082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH3)) = q11EdgeEndpointPi082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F04AtanDown ^ 2) 2 3 q11EdgeEndpointPi082F04AtanH3 q11EdgeEndpointPi082F04AtanH2 q11EdgeEndpointPi082F04AtanH3_exact hBridge33
theorem q11EdgeEndpointPi082F04AtanH1_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 1 5 = q11EdgeEndpointPi082F04AtanH1 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpointPi082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH2)) = q11EdgeEndpointPi082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F04AtanDown ^ 2) 1 4 q11EdgeEndpointPi082F04AtanH2 q11EdgeEndpointPi082F04AtanH1 q11EdgeEndpointPi082F04AtanH2_exact hBridge33
theorem q11EdgeEndpointPi082F04AtanH0_exact : hsum (-q11EdgeEndpointPi082F04AtanDown ^ 2) 0 6 = q11EdgeEndpointPi082F04AtanH0 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpointPi082F04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpointPi082F04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpointPi082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpointPi082F04AtanDown ^ 2)) * q11EdgeEndpointPi082F04AtanH1)) = q11EdgeEndpointPi082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpointPi082F04AtanDown ^ 2) 0 5 q11EdgeEndpointPi082F04AtanH1 q11EdgeEndpointPi082F04AtanH0 q11EdgeEndpointPi082F04AtanH1_exact hBridge33
theorem q11EdgeEndpointPi082F04AtanP0_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpointPi082F04AtanP0 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpointPi082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpointPi082F04AtanP1_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpointPi082F04AtanP1 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04AtanP0 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04AtanP0 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = q11EdgeEndpointPi082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04AtanDown ^ 2) 0 q11EdgeEndpointPi082F04AtanP0 q11EdgeEndpointPi082F04AtanP1 q11EdgeEndpointPi082F04AtanP0_exact hBridge19
theorem q11EdgeEndpointPi082F04AtanP2_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpointPi082F04AtanP2 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04AtanP1 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04AtanP1 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = q11EdgeEndpointPi082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04AtanDown ^ 2) 1 q11EdgeEndpointPi082F04AtanP1 q11EdgeEndpointPi082F04AtanP2 q11EdgeEndpointPi082F04AtanP1_exact hBridge19
theorem q11EdgeEndpointPi082F04AtanP3_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpointPi082F04AtanP3 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04AtanP2 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04AtanP2 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = q11EdgeEndpointPi082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04AtanDown ^ 2) 2 q11EdgeEndpointPi082F04AtanP2 q11EdgeEndpointPi082F04AtanP3 q11EdgeEndpointPi082F04AtanP2_exact hBridge19
theorem q11EdgeEndpointPi082F04AtanP4_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpointPi082F04AtanP4 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04AtanP3 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04AtanP3 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = q11EdgeEndpointPi082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04AtanDown ^ 2) 3 q11EdgeEndpointPi082F04AtanP3 q11EdgeEndpointPi082F04AtanP4 q11EdgeEndpointPi082F04AtanP3_exact hBridge19
theorem q11EdgeEndpointPi082F04AtanP5_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpointPi082F04AtanP5 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04AtanP4 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04AtanP4 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = q11EdgeEndpointPi082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04AtanDown ^ 2) 4 q11EdgeEndpointPi082F04AtanP4 q11EdgeEndpointPi082F04AtanP5 q11EdgeEndpointPi082F04AtanP4_exact hBridge19
theorem q11EdgeEndpointPi082F04AtanP6_exact : (q11EdgeEndpointPi082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpointPi082F04AtanP6 := by
  have hBridge1 : q11EdgeEndpointPi082F04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpointPi082F04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanDown) := pow_two q11EdgeEndpointPi082F04AtanDown
  have hBridge10 : (q11EdgeEndpointPi082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpointPi082F04AtanP5 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpointPi082F04AtanP5 * (q11EdgeEndpointPi082F04AtanDown ^ 2)) = q11EdgeEndpointPi082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpointPi082F04AtanDown ^ 2) 5 q11EdgeEndpointPi082F04AtanP5 q11EdgeEndpointPi082F04AtanP6 q11EdgeEndpointPi082F04AtanP5_exact hBridge19
def q11EdgeEndpointPi082F04AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F04AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F04AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpointPi082F04AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082F04AtanSeries_exact : atser q11EdgeEndpointPi082F04AtanRatio = q11EdgeEndpointPi082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpointPi082F04AtanRatio q11EdgeEndpointPi082F04AtanDown q11EdgeEndpointPi082F04AtanUp q11EdgeEndpointPi082F04AtanH0 q11EdgeEndpointPi082F04AtanP6 q11EdgeEndpointPi082F04AtanSeries
    q11EdgeEndpointPi082F04AtanDown_exact q11EdgeEndpointPi082F04AtanUp_exact q11EdgeEndpointPi082F04AtanH0_exact q11EdgeEndpointPi082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpointPi082F04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpointPi082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpointPi082F04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpointPi082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanH0) - ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanH0) + ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpointPi082F04AtanUp - q11EdgeEndpointPi082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanH0) + ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F04AtanUp - q11EdgeEndpointPi082F04AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpointPi082F04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpointPi082F04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanH0) - ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) / (13 : Rat))) = q11EdgeEndpointPi082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanH0) + ((q11EdgeEndpointPi082F04AtanDown * q11EdgeEndpointPi082F04AtanP6) / (13 : Rat))) + (q11EdgeEndpointPi082F04AtanUp - q11EdgeEndpointPi082F04AtanDown)) = q11EdgeEndpointPi082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpointPi082F04AtanShifted_exact : atanS q11EdgeEndpointPi082F04AtanReduced = q11EdgeEndpointPi082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpointPi082F04AtanReduced q11EdgeEndpointPi082F04AtanRatio q11EdgeEndpointPi082F04AtanIndex q11EdgeEndpointPi082F04AtanSeries q11EdgeEndpointPi082F04AtanShifted
    q11EdgeEndpointPi082F04AtanIndex_exact q11EdgeEndpointPi082F04AtanRatio_exact q11EdgeEndpointPi082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpointPi082F04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpointPi082F04AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpointPi082F04AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpointPi082F04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpointPi082F04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpointPi082F04AtanSeries.lo) = q11EdgeEndpointPi082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpointPi082F04AtanSeries.hi) = q11EdgeEndpointPi082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpointPi082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpointPi082F04AtanPositive_exact : atanP q11EdgeEndpointPi082F04AtanMagnitude = q11EdgeEndpointPi082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpointPi082F04AtanMagnitude q11EdgeEndpointPi082F04AtanReduced q11EdgeEndpointPi082F04AtanShifted q11EdgeEndpointPi082F04AtanPositive
    q11EdgeEndpointPi082F04AtanReduced_exact q11EdgeEndpointPi082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpointPi082F04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpointPi082F04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpointPi082F04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpointPi082F04AtanShifted.lo = q11EdgeEndpointPi082F04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpointPi082F04AtanShifted.hi = q11EdgeEndpointPi082F04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpointPi082F04AtanValue_exact : atanI q11EdgeEndpointPi082F04AtanArgument = q11EdgeEndpointPi082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpointPi082F04AtanArgument q11EdgeEndpointPi082F04AtanMagnitude q11EdgeEndpointPi082F04AtanPositive q11EdgeEndpointPi082F04AtanValue
    q11EdgeEndpointPi082F04AtanMagnitude_exact q11EdgeEndpointPi082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpointPi082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpointPi082F04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpointPi082F04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpointPi082F04AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpointPi082F04AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpointPi082F04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpointPi082F04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpointPi082F04AtanPositive.lo) = q11EdgeEndpointPi082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpointPi082F04AtanPositive.hi) = q11EdgeEndpointPi082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpointPi082F04 : EV := ⟨⟨((2248469278193 : Rat) / 1099511627776), ((562117319549 : Rat) / 274877906944)⟩, ⟨((3232849766285 : Rat) / 2199023255552), ((1616424883143 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpointPi082F04AtU_exact : edge q11EdgeEndpointPi082F04U q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F04 := by
  refine q11Edge082_exact q11EdgeEndpointPi082F04U q11EdgeEndpointPi082Y q11EdgeEndpointPi082F04LogArgument q11EdgeEndpointPi082F04AtanArgument q11EdgeEndpointPi082F04LogValue q11EdgeEndpointPi082F04AtanValue q11EdgeEndpointPi082F04
    q11EdgeEndpointPi082F04LogArgument_exact q11EdgeEndpointPi082F04AtanArgument_exact q11EdgeEndpointPi082F04LogValue_exact q11EdgeEndpointPi082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpointPi082F04U = N3.frac (21749) (5000) := by simp only [q11EdgeEndpointPi082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5000 ≤ (21749 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpointPi082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpointPi082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpointPi082F04LogValue.lo = N3.frac (3232849766285) (1099511627776) := by simp only [q11EdgeEndpointPi082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpointPi082F04LogValue.hi = N3.frac (1616424883143) (549755813888) := by simp only [q11EdgeEndpointPi082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3232849766285 : Int) * (2199023255552 : Int) = (3232849766285 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) = N3.frac (3232849766285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1616424883143 : Int) * (1099511627776 : Int) = (1616424883143 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) = N3.frac (1616424883143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpointPi082F04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpointPi082F04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3232849766285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1033826510733 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) - (1 : Rat)) = N3.frac (1033826510733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21749 : Int) * (1033826510733 : Int) * (10995116277760000 : Int) = (22484692781932017 : Int) * 5000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) - (1 : Rat))) = N3.frac (22484692781932017) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10995116277760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((22484692781932017 : Int) * 1 + (0 : Int) * 10995116277760000) * (10995116277760000 : Int) = (22484692781932017 : Int) * 10995116277760000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.lo)) = N3.frac (22484692781932017) (10995116277760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1616424883143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (516913255367 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) - (1 : Rat)) = N3.frac (516913255367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (21749 : Int) * (516913255367 : Int) * (5497558138880000 : Int) = (11242346390976883 : Int) * 5000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) - (1 : Rat))) = N3.frac (11242346390976883) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5497558138880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11242346390976883 : Int) * 1 + (0 : Int) * 5497558138880000) * (5497558138880000 : Int) = (11242346390976883 : Int) * 5497558138880000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.hi)) = N3.frac (11242346390976883) (5497558138880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995116277760000 : Nat) := by decide +kernel
  have hInt79 : (2248469278193 : Int) * 10995116277760000 ≤ (22484692781932017 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (22484692781932017 : Int) * 1099511627776 < ((2248469278193 : Int)+1) * 10995116277760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.lo))) = N3.frac (2248469278193) 1099511627776 := root129_rdn_cert (2248469278193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497558138880000 : Nat) := by decide +kernel
  have hInt83 : ((2248469278196 : Int)-1) * 5497558138880000 < (11242346390976883 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (11242346390976883 : Int) * 1099511627776 ≤ (2248469278196 : Int) * 5497558138880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.hi))) = N3.frac (2248469278196) 1099511627776 := root129_rup_cert (2248469278196 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpointPi082F04.g.lo = N3.frac (2248469278193) (1099511627776) := by simp only [q11EdgeEndpointPi082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2248469278193 : Int) * 1099511627776 = (2248469278193 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.lo))) = q11EdgeEndpointPi082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpointPi082F04.g.hi = N3.frac (562117319549) (274877906944) := by simp only [q11EdgeEndpointPi082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2248469278196 : Int) * 274877906944 = (562117319549 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpointPi082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpointPi082Y * q11EdgeEndpointPi082F04AtanValue.hi))) = q11EdgeEndpointPi082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpointPi082F04.l.lo = N3.frac (3232849766285) (2199023255552) := by simp only [q11EdgeEndpointPi082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3232849766285 : Int) * 2199023255552 = (3232849766285 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.lo) = q11EdgeEndpointPi082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpointPi082F04.l.hi = N3.frac (1616424883143) (1099511627776) := by simp only [q11EdgeEndpointPi082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1616424883143 : Int) * 1099511627776 = (1616424883143 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpointPi082F04LogValue.hi) = q11EdgeEndpointPi082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpointPi082F04.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpointPi082F04AtanValue.lo = q11EdgeEndpointPi082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpointPi082F04.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpointPi082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpointPi082F04AtanValue.hi = q11EdgeEndpointPi082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpointPi082F04_exact : edge (q11EdgeEndpointPi082X + frequencyEdge 4) q11EdgeEndpointPi082Y = q11EdgeEndpointPi082F04 := by
  rw [q11EdgeEndpointPi082F04U_exact]
  exact q11EdgeEndpointPi082F04AtU_exact

end Li2Lean.P0.Q11Data
end
