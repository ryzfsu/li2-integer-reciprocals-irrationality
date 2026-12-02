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

def q11EdgeEndpoint0082F04U : Rat := ((8633 : Rat) / 1250)
def q11EdgeEndpoint0082F04LogArgument : Rat := ((74528689 : Rat) / 1562500)
def q11EdgeEndpoint0082F04AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F04U_exact : q11EdgeEndpoint0082X + frequencyEdge 4 = q11EdgeEndpoint0082F04U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 2 + (9 : Int) * 625) * (1250 : Int) = (8633 : Int) * 625 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X + frequencyEdge 4) = N3.frac (8633) (1250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082F04U = N3.frac (8633) (1250) := by simp only [q11EdgeEndpoint0082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8633 : Int) * 1250 = (8633 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X + frequencyEdge 4) = q11EdgeEndpoint0082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082F04LogArgument_exact : q11EdgeEndpoint0082F04U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082F04LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082F04U = N3.frac (8633) (1250) := by simp only [q11EdgeEndpoint0082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8633 : Int) * (8633 : Int) * (1562500 : Int) = (74528689 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04U * q11EdgeEndpoint0082F04U) = N3.frac (74528689) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04U ^ 2) = (q11EdgeEndpoint0082F04U * q11EdgeEndpoint0082F04U) := pow_two q11EdgeEndpoint0082F04U
  have hBridge8 : (q11EdgeEndpoint0082F04U ^ 2) = N3.frac (74528689) (1562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeEndpoint0082Y ^ 2) = (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082Y) := pow_two q11EdgeEndpoint0082Y
  have hBridge16 : (q11EdgeEndpoint0082Y ^ 2) = N3.frac (0) (1) := hBridge15.trans hBridge14
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((74528689 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (74528689 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082F04U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (74528689) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082F04LogArgument = N3.frac (74528689) (1562500) := by simp only [q11EdgeEndpoint0082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74528689 : Int) * 1562500 = (74528689 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082F04U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082F04AtanArgument_exact : q11EdgeEndpoint0082F04U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F04AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082F04U = N3.frac (8633) (1250) := by simp only [q11EdgeEndpoint0082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082F04U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082F04U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082F04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082F04U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082F04AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082F04LogK : Int := 6
def q11EdgeEndpoint0082F04LogDown : Rat := ((51215725099 : Rat) / 68719476736)
def q11EdgeEndpoint0082F04LogUp : Rat := ((819451601585 : Rat) / 1099511627776)
def q11EdgeEndpoint0082F04LogY : Rat := ((-17503751637 : Rat) / 119935201835)
theorem q11EdgeEndpoint0082F04LogK_exact : logRed q11EdgeEndpoint0082F04LogArgument = q11EdgeEndpoint0082F04LogK := by
  have hBridge1 : q11EdgeEndpoint0082F04LogArgument = N3.frac (74528689) (1562500) := by simp only [q11EdgeEndpoint0082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (86209 : Int) * 74528689 + (-4112028 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082F04LogArgument.num = (74528689 : Int) ∧ q11EdgeEndpoint0082F04LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (86209) (-4112028) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 26 ≤ 74528689 := by decide +kernel
  have hInt6 : (74528689 : Nat) < 2 ^ (26 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 74528689 = 26 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 20 ≤ 1562500 := by decide +kernel
  have hInt9 : (1562500 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1562500 = 20 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 6) = 64 := by decide +kernel
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74528689 : Int) * 1 * (100000000 : Int) = (74528689 : Int) * 1562500 * (64 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F04LogArgument / pow2z (6 : Int)) = N3.frac (74528689) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (74528689 : Int) * 3 ≤ (4 : Int) * 100000000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 100000000 ≤ (74528689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (26 : Int) - 20 = 6 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74528689 : Int) - (Nat.log2 1562500 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082F04LogDown_exact : rdn (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK) = q11EdgeEndpoint0082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 6) = 64 := by decide +kernel
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeEndpoint0082F04LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogArgument = N3.frac (74528689) (1562500) := by simp only [q11EdgeEndpoint0082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74528689 : Int) * 1 * (100000000 : Int) = (74528689 : Int) * 1562500 * (64 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK) = N3.frac (74528689) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : (819451601584 : Int) * 100000000 ≤ (74528689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (74528689 : Int) * 1099511627776 < ((819451601584 : Int)+1) * 100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK)) = N3.frac (819451601584) 1099511627776 := root129_rdn_cert (819451601584 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F04LogDown = N3.frac (51215725099) (68719476736) := by simp only [q11EdgeEndpoint0082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (819451601584 : Int) * 68719476736 = (51215725099 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK)) = q11EdgeEndpoint0082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F04LogUp_exact : rup (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK) = q11EdgeEndpoint0082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 6) = 64 := by decide +kernel
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeEndpoint0082F04LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogArgument = N3.frac (74528689) (1562500) := by simp only [q11EdgeEndpoint0082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74528689 : Int) * 1 * (100000000 : Int) = (74528689 : Int) * 1562500 * (64 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK) = N3.frac (74528689) (100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000000 : Nat) := by decide +kernel
  have hInt17 : ((819451601585 : Int)-1) * 100000000 < (74528689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (74528689 : Int) * 1099511627776 ≤ (819451601585 : Int) * 100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK)) = N3.frac (819451601585) 1099511627776 := root129_rup_cert (819451601585 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F04LogUp = N3.frac (819451601585) (1099511627776) := by simp only [q11EdgeEndpoint0082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (819451601585 : Int) * 1099511627776 = (819451601585 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082F04LogArgument / pow2z q11EdgeEndpoint0082F04LogK)) = q11EdgeEndpoint0082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F04LogY_exact : logCoordinate q11EdgeEndpoint0082F04LogDown = q11EdgeEndpoint0082F04LogY := by
  have hBridge1 : q11EdgeEndpoint0082F04LogDown = N3.frac (51215725099) (68719476736) := by simp only [q11EdgeEndpoint0082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((51215725099 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17503751637 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082F04LogDown - (1 : Rat)) = N3.frac (-17503751637) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((51215725099 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (119935201835 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082F04LogDown + (1 : Rat)) = N3.frac (119935201835) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-17503751637 : Int) * 68719476736 * (119935201835 : Int) = (-17503751637 : Int) * 68719476736 * (119935201835 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082F04LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F04LogDown + (1 : Rat))) = N3.frac (-17503751637) (119935201835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082F04LogDown = ((q11EdgeEndpoint0082F04LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082F04LogDown = N3.frac (-17503751637) (119935201835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-17503751637 : Int) * 119935201835 = (-17503751637 : Int) * 119935201835 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082F04LogDown = q11EdgeEndpoint0082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082F04LogH0 : Rat := ((47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868 : Rat) / 47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125)
def q11EdgeEndpoint0082F04LogH1 : Rat := ((3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341 : Rat) / 9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375)
def q11EdgeEndpoint0082F04LogH2 : Rat := ((46544458998632942121070284822828172638926055444597845710868062878688 : Rat) / 229176850699663173733972498928025236182809399715422102049352612703125)
def q11EdgeEndpoint0082F04LogH3 : Rat := ((2314399766702775631961913904160548667137534727 : Rat) / 15932260785167709562360173196266184029323448125)
def q11EdgeEndpoint0082F04LogH4 : Rat := ((160986410923552082657396 : Rat) / 1424060811281016549355275)
def q11EdgeEndpoint0082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F04LogP1 : Rat := ((306381321369780179769 : Rat) / 14384452639202187367225)
def q11EdgeEndpoint0082F04LogP2 : Rat := ((93869514084292521051224771047993956893361 : Rat) / 206912477729450773537145106445015377004200625)
def q11EdgeEndpoint0082F04LogP3 : Rat := ((28759865761484733743012919875111055608758071216733667342613609 : Rat) / 2976322736359261996545097388675652417958563632667819507134449515625)
def q11EdgeEndpoint0082F04LogP4 : Rat := ((8811485674421191976931705831244097998223916200640853610957997188943793850325876321 : Rat) / 42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625)
def q11EdgeEndpoint0082F04LogP5 : Rat := ((2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849 : Rat) / 615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625)
def q11EdgeEndpoint0082F04LogP6 : Rat := ((827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881 : Rat) / 8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625)
theorem q11EdgeEndpoint0082F04LogH6_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 6 0 = q11EdgeEndpoint0082F04LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082F04LogH5_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 5 1 = q11EdgeEndpoint0082F04LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (306381321369780179769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14384452639202187367225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH6)) = q11EdgeEndpoint0082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 5 0 q11EdgeEndpoint0082F04LogH6 q11EdgeEndpoint0082F04LogH5 q11EdgeEndpoint0082F04LogH6_exact hBridge32
theorem q11EdgeEndpoint0082F04LogH4_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 4 2 = q11EdgeEndpoint0082F04LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH4 = N3.frac (160986410923552082657396) (1424060811281016549355275) := by simp only [q11EdgeEndpoint0082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (158228979031224061039475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (306381321369780179769 : Int) * (1 : Int) * (158228979031224061039475 : Int) = (306381321369780179769 : Int) * 14384452639202187367225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH5) = N3.frac (306381321369780179769) (158228979031224061039475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (158228979031224061039475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1424060811281016549355275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 158228979031224061039475 + (306381321369780179769 : Int) * 9) * (1424060811281016549355275 : Int) = (160986410923552082657396 : Int) * 9 * 158228979031224061039475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH5)) = N3.frac (160986410923552082657396) (1424060811281016549355275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1424060811281016549355275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1424060811281016549355275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (160986410923552082657396 : Int) * 1424060811281016549355275 = (160986410923552082657396 : Int) * 1424060811281016549355275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH5)) = q11EdgeEndpoint0082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 4 1 q11EdgeEndpoint0082F04LogH5 q11EdgeEndpoint0082F04LogH4 q11EdgeEndpoint0082F04LogH5_exact hBridge32
theorem q11EdgeEndpoint0082F04LogH3_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 3 3 = q11EdgeEndpoint0082F04LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH3 = N3.frac (2314399766702775631961913904160548667137534727) (15932260785167709562360173196266184029323448125) := by simp only [q11EdgeEndpoint0082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F04LogH4 = N3.frac (160986410923552082657396) (1424060811281016549355275) := by simp only [q11EdgeEndpoint0082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1424060811281016549355275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2276037255023958508908596170895169147046206875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (306381321369780179769 : Int) * (160986410923552082657396 : Int) * (2276037255023958508908596170895169147046206875 : Int) = (5480358811259589007616819037911360013046836 : Int) * 14384452639202187367225 * 1424060811281016549355275 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH4) = N3.frac (5480358811259589007616819037911360013046836) (2276037255023958508908596170895169147046206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2276037255023958508908596170895169147046206875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15932260785167709562360173196266184029323448125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2276037255023958508908596170895169147046206875 + (5480358811259589007616819037911360013046836 : Int) * 7) * (15932260785167709562360173196266184029323448125 : Int) = (2314399766702775631961913904160548667137534727 : Int) * 7 * 2276037255023958508908596170895169147046206875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH4)) = N3.frac (2314399766702775631961913904160548667137534727) (15932260785167709562360173196266184029323448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15932260785167709562360173196266184029323448125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15932260785167709562360173196266184029323448125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2314399766702775631961913904160548667137534727 : Int) * 15932260785167709562360173196266184029323448125 = (2314399766702775631961913904160548667137534727 : Int) * 15932260785167709562360173196266184029323448125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH4)) = q11EdgeEndpoint0082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 3 2 q11EdgeEndpoint0082F04LogH4 q11EdgeEndpoint0082F04LogH3 q11EdgeEndpoint0082F04LogH4_exact hBridge32
theorem q11EdgeEndpoint0082F04LogH2_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 2 4 = q11EdgeEndpoint0082F04LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH2 = N3.frac (46544458998632942121070284822828172638926055444597845710868062878688) (229176850699663173733972498928025236182809399715422102049352612703125) := by simp only [q11EdgeEndpoint0082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F04LogH3 = N3.frac (2314399766702775631961913904160548667137534727) (15932260785167709562360173196266184029323448125) := by simp only [q11EdgeEndpoint0082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15932260785167709562360173196266184029323448125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (229176850699663173733972498928025236182809399715422102049352612703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (306381321369780179769 : Int) * (2314399766702775631961913904160548667137534727 : Int) * (229176850699663173733972498928025236182809399715422102049352612703125 : Int) = (709088858700307374275785037223125402364175501513425300997540338063 : Int) * 14384452639202187367225 * 15932260785167709562360173196266184029323448125 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH3) = N3.frac (709088858700307374275785037223125402364175501513425300997540338063) (229176850699663173733972498928025236182809399715422102049352612703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (229176850699663173733972498928025236182809399715422102049352612703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (229176850699663173733972498928025236182809399715422102049352612703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 229176850699663173733972498928025236182809399715422102049352612703125 + (709088858700307374275785037223125402364175501513425300997540338063 : Int) * 5) * (229176850699663173733972498928025236182809399715422102049352612703125 : Int) = (46544458998632942121070284822828172638926055444597845710868062878688 : Int) * 5 * 229176850699663173733972498928025236182809399715422102049352612703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH3)) = N3.frac (46544458998632942121070284822828172638926055444597845710868062878688) (229176850699663173733972498928025236182809399715422102049352612703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229176850699663173733972498928025236182809399715422102049352612703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (229176850699663173733972498928025236182809399715422102049352612703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46544458998632942121070284822828172638926055444597845710868062878688 : Int) * 229176850699663173733972498928025236182809399715422102049352612703125 = (46544458998632942121070284822828172638926055444597845710868062878688 : Int) * 229176850699663173733972498928025236182809399715422102049352612703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH3)) = q11EdgeEndpoint0082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 2 3 q11EdgeEndpoint0082F04LogH3 q11EdgeEndpoint0082F04LogH2 q11EdgeEndpoint0082F04LogH3_exact hBridge32
theorem q11EdgeEndpoint0082F04LogH1_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 1 5 = q11EdgeEndpoint0082F04LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH1 = N3.frac (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341) (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375) := by simp only [q11EdgeEndpoint0082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F04LogH2 = N3.frac (46544458998632942121070284822828172638926055444597845710868062878688) (229176850699663173733972498928025236182809399715422102049352612703125) := by simp only [q11EdgeEndpoint0082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (229176850699663173733972498928025236182809399715422102049352612703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3296583554890815599900637992450216951767222513442670346155181357081945211574994934280078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (306381321369780179769 : Int) * (46544458998632942121070284822828172638926055444597845710868062878688 : Int) * (3296583554890815599900637992450216951767222513442670346155181357081945211574994934280078125 : Int) = (14260352850442716416935394860639088573599654881854974192051393768358410075170044278863072 : Int) * 14384452639202187367225 * 229176850699663173733972498928025236182809399715422102049352612703125 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH2) = N3.frac (14260352850442716416935394860639088573599654881854974192051393768358410075170044278863072) (3296583554890815599900637992450216951767222513442670346155181357081945211574994934280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3296583554890815599900637992450216951767222513442670346155181357081945211574994934280078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3296583554890815599900637992450216951767222513442670346155181357081945211574994934280078125 + (14260352850442716416935394860639088573599654881854974192051393768358410075170044278863072 : Int) * 3) * (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 : Int) = (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341 : Int) * 3 * 3296583554890815599900637992450216951767222513442670346155181357081945211574994934280078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH2)) = N3.frac (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341) (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341 : Int) * 9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 = (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341 : Int) * 9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH2)) = q11EdgeEndpoint0082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 1 4 q11EdgeEndpoint0082F04LogH2 q11EdgeEndpoint0082F04LogH1 q11EdgeEndpoint0082F04LogH2_exact hBridge32
theorem q11EdgeEndpoint0082F04LogH0_exact : hsum (q11EdgeEndpoint0082F04LogY ^ 2) 0 6 = q11EdgeEndpoint0082F04LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge8 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F04LogH0 = N3.frac (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868) (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125) := by simp only [q11EdgeEndpoint0082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F04LogH1 = N3.frac (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341) (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375) := by simp only [q11EdgeEndpoint0082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (306381321369780179769 : Int) * (3339364613442143749151444177032134217488021478088235268731335538387020441800505067116667341 : Int) * (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) = (341039647600629735336595068486274603330730724655167600654765769486900270720351060065222255602178040283717074743 : Int) * 14384452639202187367225 * 9889750664672446799701913977350650855301667540328011038465544071245835634724984802840234375 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH1) = N3.frac (341039647600629735336595068486274603330730724655167600654765769486900270720351060065222255602178040283717074743) (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 + (341039647600629735336595068486274603330730724655167600654765769486900270720351060065222255602178040283717074743 : Int) * 1) * (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) = (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868 : Int) * 1 * 47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH1)) = N3.frac (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868) (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868 : Int) * 47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 = (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868 : Int) * 47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F04LogY ^ 2) * q11EdgeEndpoint0082F04LogH1)) = q11EdgeEndpoint0082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 0 5 q11EdgeEndpoint0082F04LogH1 q11EdgeEndpoint0082F04LogH0 q11EdgeEndpoint0082F04LogH1_exact hBridge32
theorem q11EdgeEndpoint0082F04LogP0_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F04LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F04LogP1_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F04LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP1 = N3.frac (306381321369780179769) (14384452639202187367225) := by simp only [q11EdgeEndpoint0082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge10 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (306381321369780179769 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 1 * 14384452639202187367225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogP0 * (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (306381321369780179769 : Int) * 14384452639202187367225 = (306381321369780179769 : Int) * 14384452639202187367225 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04LogP0 * (q11EdgeEndpoint0082F04LogY ^ 2)) = q11EdgeEndpoint0082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 0 q11EdgeEndpoint0082F04LogP0 q11EdgeEndpoint0082F04LogP1 q11EdgeEndpoint0082F04LogP0_exact hBridge19
theorem q11EdgeEndpoint0082F04LogP2_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F04LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP2 = N3.frac (93869514084292521051224771047993956893361) (206912477729450773537145106445015377004200625) := by simp only [q11EdgeEndpoint0082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04LogP1 = N3.frac (306381321369780179769) (14384452639202187367225) := by simp only [q11EdgeEndpoint0082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge10 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge9.trans hBridge8
  have hInt11 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (206912477729450773537145106445015377004200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (306381321369780179769 : Int) * (306381321369780179769 : Int) * (206912477729450773537145106445015377004200625 : Int) = (93869514084292521051224771047993956893361 : Int) * 14384452639202187367225 * 14384452639202187367225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogP1 * (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (93869514084292521051224771047993956893361) (206912477729450773537145106445015377004200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206912477729450773537145106445015377004200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (206912477729450773537145106445015377004200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93869514084292521051224771047993956893361 : Int) * 206912477729450773537145106445015377004200625 = (93869514084292521051224771047993956893361 : Int) * 206912477729450773537145106445015377004200625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04LogP1 * (q11EdgeEndpoint0082F04LogY ^ 2)) = q11EdgeEndpoint0082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 1 q11EdgeEndpoint0082F04LogP1 q11EdgeEndpoint0082F04LogP2 q11EdgeEndpoint0082F04LogP1_exact hBridge19
theorem q11EdgeEndpoint0082F04LogP3_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F04LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP3 = N3.frac (28759865761484733743012919875111055608758071216733667342613609) (2976322736359261996545097388675652417958563632667819507134449515625) := by simp only [q11EdgeEndpoint0082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04LogP2 = N3.frac (93869514084292521051224771047993956893361) (206912477729450773537145106445015377004200625) := by simp only [q11EdgeEndpoint0082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge10 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge9.trans hBridge8
  have hInt11 : (206912477729450773537145106445015377004200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2976322736359261996545097388675652417958563632667819507134449515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93869514084292521051224771047993956893361 : Int) * (306381321369780179769 : Int) * (2976322736359261996545097388675652417958563632667819507134449515625 : Int) = (28759865761484733743012919875111055608758071216733667342613609 : Int) * 206912477729450773537145106445015377004200625 * 14384452639202187367225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogP2 * (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (28759865761484733743012919875111055608758071216733667342613609) (2976322736359261996545097388675652417958563632667819507134449515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2976322736359261996545097388675652417958563632667819507134449515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2976322736359261996545097388675652417958563632667819507134449515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28759865761484733743012919875111055608758071216733667342613609 : Int) * 2976322736359261996545097388675652417958563632667819507134449515625 = (28759865761484733743012919875111055608758071216733667342613609 : Int) * 2976322736359261996545097388675652417958563632667819507134449515625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04LogP2 * (q11EdgeEndpoint0082F04LogY ^ 2)) = q11EdgeEndpoint0082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 2 q11EdgeEndpoint0082F04LogP2 q11EdgeEndpoint0082F04LogP3 q11EdgeEndpoint0082F04LogP2_exact hBridge19
theorem q11EdgeEndpoint0082F04LogP4_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F04LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP4 = N3.frac (8811485674421191976931705831244097998223916200640853610957997188943793850325876321) (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625) := by simp only [q11EdgeEndpoint0082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04LogP3 = N3.frac (28759865761484733743012919875111055608758071216733667342613609) (2976322736359261996545097388675652417958563632667819507134449515625) := by simp only [q11EdgeEndpoint0082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge10 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge9.trans hBridge8
  have hInt11 : (2976322736359261996545097388675652417958563632667819507134449515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28759865761484733743012919875111055608758071216733667342613609 : Int) * (306381321369780179769 : Int) * (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 : Int) = (8811485674421191976931705831244097998223916200640853610957997188943793850325876321 : Int) * 2976322736359261996545097388675652417958563632667819507134449515625 * 14384452639202187367225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogP3 * (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (8811485674421191976931705831244097998223916200640853610957997188943793850325876321) (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8811485674421191976931705831244097998223916200640853610957997188943793850325876321 : Int) * 42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 = (8811485674421191976931705831244097998223916200640853610957997188943793850325876321 : Int) * 42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04LogP3 * (q11EdgeEndpoint0082F04LogY ^ 2)) = q11EdgeEndpoint0082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 3 q11EdgeEndpoint0082F04LogP3 q11EdgeEndpoint0082F04LogP4 q11EdgeEndpoint0082F04LogP3_exact hBridge19
theorem q11EdgeEndpoint0082F04LogP5_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F04LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP5 = N3.frac (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849) (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625) := by simp only [q11EdgeEndpoint0082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04LogP4 = N3.frac (8811485674421191976931705831244097998223916200640853610957997188943793850325876321) (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625) := by simp only [q11EdgeEndpoint0082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge10 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge9.trans hBridge8
  have hInt11 : (42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8811485674421191976931705831244097998223916200640853610957997188943793850325876321 : Int) * (306381321369780179769 : Int) * (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 : Int) = (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849 : Int) * 42812773440140462336371921979872947425548344330424290209807550091973314436038895250390625 * 14384452639202187367225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogP4 * (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849) (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849 : Int) * 615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 = (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849 : Int) * 615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04LogP4 * (q11EdgeEndpoint0082F04LogY ^ 2)) = q11EdgeEndpoint0082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 4 q11EdgeEndpoint0082F04LogP4 q11EdgeEndpoint0082F04LogP5 q11EdgeEndpoint0082F04LogP4_exact hBridge19
theorem q11EdgeEndpoint0082F04LogP6_exact : (q11EdgeEndpoint0082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F04LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082F04LogP6 = N3.frac (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881) (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625) := by simp only [q11EdgeEndpoint0082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04LogP5 = N3.frac (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849) (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625) := by simp only [q11EdgeEndpoint0082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge10 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge9.trans hBridge8
  have hInt11 : (615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2699674624160053465006374133613036501462567234049138551281097575528547143450351016920979266211840349849 : Int) * (306381321369780179769 : Int) * (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 : Int) = (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881 : Int) * 615838311902593783930567605022870834743660758305824830740294320307320566984079874541905781450483412621572265625 * 14384452639202187367225 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04LogP5 * (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881) (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881 : Int) * 8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 = (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881 : Int) * 8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04LogP5 * (q11EdgeEndpoint0082F04LogY ^ 2)) = q11EdgeEndpoint0082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04LogY ^ 2) 5 q11EdgeEndpoint0082F04LogP5 q11EdgeEndpoint0082F04LogP6 q11EdgeEndpoint0082F04LogP5_exact hBridge19
def q11EdgeEndpoint0082F04LogPositive : QI := ⟨((1062374807769 : Rat) / 274877906944), ((1062374807785 : Rat) / 274877906944)⟩
theorem q11EdgeEndpoint0082F04LogPositive_exact : logPos q11EdgeEndpoint0082F04LogArgument q11EdgeEndpoint0082F04LogK = q11EdgeEndpoint0082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082F04LogArgument q11EdgeEndpoint0082F04LogK q11EdgeEndpoint0082F04LogDown q11EdgeEndpoint0082F04LogUp q11EdgeEndpoint0082F04LogY q11EdgeEndpoint0082F04LogH0 q11EdgeEndpoint0082F04LogP6 q11EdgeEndpoint0082F04LogPositive
    q11EdgeEndpoint0082F04LogDown_exact q11EdgeEndpoint0082F04LogUp_exact q11EdgeEndpoint0082F04LogY_exact q11EdgeEndpoint0082F04LogH0_exact q11EdgeEndpoint0082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04LogDown = N3.frac (51215725099) (68719476736) := by simp only [q11EdgeEndpoint0082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F04LogUp = N3.frac (819451601585) (1099511627776) := by simp only [q11EdgeEndpoint0082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F04LogY = N3.frac (-17503751637) (119935201835) := by simp only [q11EdgeEndpoint0082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F04LogH0 = N3.frac (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868) (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125) := by simp only [q11EdgeEndpoint0082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082F04LogP6 = N3.frac (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881) (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625) := by simp only [q11EdgeEndpoint0082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (51215725099 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (119935201835 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-17503751637 : Int) * 1 < (0 : Int) * 119935201835 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeEndpoint0082F04LogY) = N3.frac (17503751637) (119935201835) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17503751637) (119935201835))
  have hInt18 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-17503751637 : Int) * (47760589664100351097990300655247328878592609114203679567657428433150583928494501399791967427289400812144781527868 : Int) * (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) = (-835989499517081800663722472504407605498542756038843776183807165191969878505891519822107441314867527938328349149426866119916 : Int) * 119935201835 * 47419550016499721362653705586761054275261878389548511967002662663663683657774150339726745171687222771861064453125 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0) = N3.frac (-835989499517081800663722472504407605498542756038843776183807165191969878505891519822107441314867527938328349149426866119916) (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-835989499517081800663722472504407605498542756038843776183807165191969878505891519822107441314867527938328349149426866119916 : Int) * (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) = (-1671978999034163601327444945008815210997085512077687552367614330383939757011783039644214882629735055876656698298853732239832 : Int) * 1 * 5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) = N3.frac (-1671978999034163601327444945008815210997085512077687552367614330383939757011783039644214882629735055876656698298853732239832) (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1062445629364025454295707202986295638728220924701169831420958430821718561596149174696852159757484100572451810380143838426699440956852401123046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17503751637 : Int) * (827129878618621863878992261395301003997620044212078191484468468792646033751671260374405210158785986155174802732491072004881 : Int) * (1062445629364025454295707202986295638728220924701169831420958430821718561596149174696852159757484100572451810380143838426699440956852401123046875 : Int) = (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * 119935201835 * 8858497030969084993124922796660716010444031823321021982094356733290759977117682020673710902397499605395580567500229266001797119140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) = N3.frac (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197) (1062445629364025454295707202986295638728220924701169831420958430821718561596149174696852159757484100572451810380143838426699440956852401123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (119935201835 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-17503751637 : Int) * (-17503751637 : Int) * (14384452639202187367225 : Int) = (306381321369780179769 : Int) * 119935201835 * 119935201835 := by decide +kernel
  have hBridge37 : (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) = N3.frac (306381321369780179769) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeEndpoint0082F04LogY ^ 2) = (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogY) := pow_two q11EdgeEndpoint0082F04LogY
  have hBridge39 : (q11EdgeEndpoint0082F04LogY ^ 2) = N3.frac (306381321369780179769) (14384452639202187367225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 14384452639202187367225 - (306381321369780179769 : Int) * 1) * (14384452639202187367225 : Int) = (14078071317832407187456 : Int) * 1 * 14384452639202187367225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2)) = N3.frac (14078071317832407187456) (14384452639202187367225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1062445629364025454295707202986295638728220924701169831420958430821718561596149174696852159757484100572451810380143838426699440956852401123046875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14384452639202187367225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1039816092879545640646925754937773257710216461476034976324519248531943581864570537284396367058880418031869880662728990880085906659737600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14078071317832407187456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * 14384452639202187367225 * (1039816092879545640646925754937773257710216461476034976324519248531943581864570537284396367058880418031869880662728990880085906659737600000000000 : Int) = (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * 1062445629364025454295707202986295638728220924701169831420958430821718561596149174696852159757484100572451810380143838426699440956852401123046875 * (14078071317832407187456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))) = N3.frac (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197) (1039816092879545640646925754937773257710216461476034976324519248531943581864570537284396367058880418031869880662728990880085906659737600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1039816092879545640646925754937773257710216461476034976324519248531943581864570537284396367058880418031869880662728990880085906659737600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) = (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * 1 * 1039816092879545640646925754937773257710216461476034976324519248531943581864570537284396367058880418031869880662728990880085906659737600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2)))) = N3.frac (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197) (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeEndpoint0082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeEndpoint0082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeEndpoint0082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeEndpoint0082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((819451601585 : Int) * 68719476736 - (51215725099 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeEndpoint0082F04LogUp - q11EdgeEndpoint0082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (819451601584 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51215725099 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (819451601584 : Int) = (1 : Int) * 1099511627776 * (51215725099 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F04LogUp - q11EdgeEndpoint0082F04LogDown) / q11EdgeEndpoint0082F04LogDown) = N3.frac (1) (819451601584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (103981609287954564064692575493777325771021646147603497632451924853194358186457053728439636705888041803186988066272899088008590665973760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1671978999034163601327444945008815210997085512077687552367614330383939757011783039644214882629735055876656698298853732239832 : Int) * 519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 - (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * 5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375) * (103981609287954564064692575493777325771021646147603497632451924853194358186457053728439636705888041803186988066272899088008590665973760000000000 : Int) = (-30569142327987778615460686216027531365618607894059808454175663981451536584373232933691869159489386671495152549712442172804269988316886299270049 : Int) * 5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 * 519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) = N3.frac (-30569142327987778615460686216027531365618607894059808454175663981451536584373232933691869159489386671495152549712442172804269988316886299270049) (103981609287954564064692575493777325771021646147603497632451924853194358186457053728439636705888041803186988066272899088008590665973760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeEndpoint0082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (103981609287954564064692575493777325771021646147603497632451924853194358186457053728439636705888041803186988066272899088008590665973760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5077227016013406448471317162782095984913166315800952032834566643222380770823098326583966636029689541171239651673481400781669466112000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-30569142327987778615460686216027531365618607894059808454175663981451536584373232933691869159489386671495152549712442172804269988316886299270049 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 103981609287954564064692575493777325771021646147603497632451924853194358186457053728439636705888041803186988066272899088008590665973760000000000) * (5077227016013406448471317162782095984913166315800952032834566643222380770823098326583966636029689541171239651673481400781669466112000000000000000000000 : Int) = (19622959644541083593774082420122823945810836328353354632040813692038002130983270319213534292563246189718027507555978925963226490128263690311884854532099 : Int) * 103981609287954564064692575493777325771021646147603497632451924853194358186457053728439636705888041803186988066272899088008590665973760000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogK : Rat) * L2.lo)) = N3.frac (19622959644541083593774082420122823945810836328353354632040813692038002130983270319213534292563246189718027507555978925963226490128263690311884854532099) (5077227016013406448471317162782095984913166315800952032834566643222380770823098326583966636029689541171239651673481400781669466112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1671978999034163601327444945008815210997085512077687552367614330383939757011783039644214882629735055876656698298853732239832 : Int) * 519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 + (14477875966882313748555901965308331852831085392981176019368264420704161426842373075264348430218179235096300289349992674693320675740197 : Int) * 5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375) * (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) = (-152845711610983141143538803583025852897476375764636871484915967868521154080457841814774599646918236497039404278369610285321364592197790144869851 : Int) * 5687273302153771661851133410758854148420923032131725537286377206548922620054733787840761000913918790633764923763490771484375 * 519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) = N3.frac (-152845711610983141143538803583025852897476375764636871484915967868521154080457841814774599646918236497039404278369610285321364592197790144869851) (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (819451601584 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6752052551165880783421595811284241933183223775818408937172202912545088193925782709638937448434288428778375848459279161558999393894400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-152845711610983141143538803583025852897476375764636871484915967868521154080457841814774599646918236497039404278369610285321364592197790144869851 : Int) * 819451601584 + (1 : Int) * 519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000) * (6752052551165880783421595811284241933183223775818408937172202912545088193925782709638937448434288428778375848459279161558999393894400000000000 : Int) = (-1985009241692840034133944868374360987597604403382903611976429699642898098636930156920780020596252263174680235250550887004201858896033638245063 : Int) * 519908046439772820323462877468886628855108230738017488162259624265971790932285268642198183529440209015934940331364495440042953329868800000000000 * 819451601584 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogUp - q11EdgeEndpoint0082F04LogDown) / q11EdgeEndpoint0082F04LogDown)) = N3.frac (-1985009241692840034133944868374360987597604403382903611976429699642898098636930156920780020596252263174680235250550887004201858896033638245063) (6752052551165880783421595811284241933183223775818408937172202912545088193925782709638937448434288428778375848459279161558999393894400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeEndpoint0082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6752052551165880783421595811284241933183223775818408937172202912545088193925782709638937448434288428778375848459279161558999393894400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (65938013194979304525601521594572675128742419685726649777072294067823126893806471773817748519866097937288826645110148062099603456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1985009241692840034133944868374360987597604403382903611976429699642898098636930156920780020596252263174680235250550887004201858896033638245063 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 6752052551165880783421595811284241933183223775818408937172202912545088193925782709638937448434288428778375848459279161558999393894400000000000) * (65938013194979304525601521594572675128742419685726649777072294067823126893806471773817748519866097937288826645110148062099603456000000000000000000000 : Int) = (254843631751039616788577410246870899674823447354151316234121753815426396670617261188441181325538457606027367911574000080842609709531279196943189532273 : Int) * 6752052551165880783421595811284241933183223775818408937172202912545088193925782709638937448434288428778375848459279161558999393894400000000000 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogUp - q11EdgeEndpoint0082F04LogDown) / q11EdgeEndpoint0082F04LogDown)) + ((q11EdgeEndpoint0082F04LogK : Rat) * L2.hi)) = N3.frac (254843631751039616788577410246870899674823447354151316234121753815426396670617261188441181325538457606027367911574000080842609709531279196943189532273) (65938013194979304525601521594572675128742419685726649777072294067823126893806471773817748519866097937288826645110148062099603456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5077227016013406448471317162782095984913166315800952032834566643222380770823098326583966636029689541171239651673481400781669466112000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (4249499231076 : Int) * 5077227016013406448471317162782095984913166315800952032834566643222380770823098326583966636029689541171239651673481400781669466112000000000000000000000 ≤ (19622959644541083593774082420122823945810836328353354632040813692038002130983270319213534292563246189718027507555978925963226490128263690311884854532099 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (19622959644541083593774082420122823945810836328353354632040813692038002130983270319213534292563246189718027507555978925963226490128263690311884854532099 : Int) * 1099511627776 < ((4249499231076 : Int)+1) * 5077227016013406448471317162782095984913166315800952032834566643222380770823098326583966636029689541171239651673481400781669466112000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogK : Rat) * L2.lo))) = N3.frac (4249499231076) 1099511627776 := root129_rdn_cert (4249499231076 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (65938013194979304525601521594572675128742419685726649777072294067823126893806471773817748519866097937288826645110148062099603456000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((4249499231140 : Int)-1) * 65938013194979304525601521594572675128742419685726649777072294067823126893806471773817748519866097937288826645110148062099603456000000000000000000000 < (254843631751039616788577410246870899674823447354151316234121753815426396670617261188441181325538457606027367911574000080842609709531279196943189532273 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (254843631751039616788577410246870899674823447354151316234121753815426396670617261188441181325538457606027367911574000080842609709531279196943189532273 : Int) * 1099511627776 ≤ (4249499231140 : Int) * 65938013194979304525601521594572675128742419685726649777072294067823126893806471773817748519866097937288826645110148062099603456000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogUp - q11EdgeEndpoint0082F04LogDown) / q11EdgeEndpoint0082F04LogDown)) + ((q11EdgeEndpoint0082F04LogK : Rat) * L2.hi))) = N3.frac (4249499231140) 1099511627776 := root129_rup_cert (4249499231140 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeEndpoint0082F04LogPositive.lo = N3.frac (1062374807769) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeEndpoint0082F04LogPositive.hi = N3.frac (1062374807785) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (4249499231076 : Int) * 274877906944 = (1062374807769 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) - ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (4249499231140 : Int) * 274877906944 = (1062374807785 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F04LogY * q11EdgeEndpoint0082F04LogH0)) + ((2 : Rat) * (((-q11EdgeEndpoint0082F04LogY) * q11EdgeEndpoint0082F04LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F04LogY ^ 2))))) + ((q11EdgeEndpoint0082F04LogUp - q11EdgeEndpoint0082F04LogDown) / q11EdgeEndpoint0082F04LogDown)) + ((q11EdgeEndpoint0082F04LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeEndpoint0082F04LogValue : QI := ⟨((1062374807769 : Rat) / 274877906944), ((1062374807785 : Rat) / 274877906944)⟩
theorem q11EdgeEndpoint0082F04LogValue_exact : logI q11EdgeEndpoint0082F04LogArgument = q11EdgeEndpoint0082F04LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082F04LogArgument q11EdgeEndpoint0082F04LogK q11EdgeEndpoint0082F04LogPositive q11EdgeEndpoint0082F04LogValue q11EdgeEndpoint0082F04LogK_exact q11EdgeEndpoint0082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04LogArgument = N3.frac (74528689) (1562500) := by simp only [q11EdgeEndpoint0082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (74528689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F04LogPositive.lo = N3.frac (1062374807769) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F04LogPositive.hi = N3.frac (1062374807785) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F04LogValue.lo = N3.frac (1062374807769) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F04LogValue.hi = N3.frac (1062374807785) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1062374807769 : Int) * 274877906944 = (1062374807769 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F04LogPositive.lo = q11EdgeEndpoint0082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1062374807785 : Int) * 274877906944 = (1062374807785 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F04LogPositive.hi = q11EdgeEndpoint0082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082F04AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082F04AtanArgument = q11EdgeEndpoint0082F04AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F04AtanArgument = q11EdgeEndpoint0082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F04AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082F04AtanMagnitude = q11EdgeEndpoint0082F04AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082F04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F04AtanMagnitude = q11EdgeEndpoint0082F04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F04AtanIndex_exact : atIdx q11EdgeEndpoint0082F04AtanReduced = q11EdgeEndpoint0082F04AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082F04AtanIndex]
theorem q11EdgeEndpoint0082F04AtanRatio_exact : (q11EdgeEndpoint0082F04AtanReduced - (q11EdgeEndpoint0082F04AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082F04AtanReduced * ((q11EdgeEndpoint0082F04AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082F04AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F04AtanReduced - ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F04AtanReduced * ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082F04AtanReduced * ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F04AtanReduced - ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F04AtanReduced * ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082F04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F04AtanReduced - ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F04AtanReduced * ((q11EdgeEndpoint0082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082F04AtanDown_exact : rdn q11EdgeEndpoint0082F04AtanRatio = q11EdgeEndpoint0082F04AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082F04AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082F04AtanRatio) = q11EdgeEndpoint0082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082F04AtanUp_exact : rup q11EdgeEndpoint0082F04AtanRatio = q11EdgeEndpoint0082F04AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082F04AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082F04AtanRatio) = q11EdgeEndpoint0082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082F04AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082F04AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082F04AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082F04AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F04AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F04AtanH6_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082F04AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082F04AtanH5_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082F04AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH6)) = q11EdgeEndpoint0082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F04AtanDown ^ 2) 5 0 q11EdgeEndpoint0082F04AtanH6 q11EdgeEndpoint0082F04AtanH5 q11EdgeEndpoint0082F04AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082F04AtanH4_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082F04AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH5)) = q11EdgeEndpoint0082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F04AtanDown ^ 2) 4 1 q11EdgeEndpoint0082F04AtanH5 q11EdgeEndpoint0082F04AtanH4 q11EdgeEndpoint0082F04AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082F04AtanH3_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082F04AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F04AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH4)) = q11EdgeEndpoint0082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F04AtanDown ^ 2) 3 2 q11EdgeEndpoint0082F04AtanH4 q11EdgeEndpoint0082F04AtanH3 q11EdgeEndpoint0082F04AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082F04AtanH2_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082F04AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F04AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH3)) = q11EdgeEndpoint0082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F04AtanDown ^ 2) 2 3 q11EdgeEndpoint0082F04AtanH3 q11EdgeEndpoint0082F04AtanH2 q11EdgeEndpoint0082F04AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082F04AtanH1_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082F04AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F04AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH2)) = q11EdgeEndpoint0082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F04AtanDown ^ 2) 1 4 q11EdgeEndpoint0082F04AtanH2 q11EdgeEndpoint0082F04AtanH1 q11EdgeEndpoint0082F04AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082F04AtanH0_exact : hsum (-q11EdgeEndpoint0082F04AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082F04AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F04AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F04AtanDown ^ 2)) * q11EdgeEndpoint0082F04AtanH1)) = q11EdgeEndpoint0082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F04AtanDown ^ 2) 0 5 q11EdgeEndpoint0082F04AtanH1 q11EdgeEndpoint0082F04AtanH0 q11EdgeEndpoint0082F04AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082F04AtanP0_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F04AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F04AtanP1_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F04AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04AtanP0 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04AtanP0 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = q11EdgeEndpoint0082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04AtanDown ^ 2) 0 q11EdgeEndpoint0082F04AtanP0 q11EdgeEndpoint0082F04AtanP1 q11EdgeEndpoint0082F04AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082F04AtanP2_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F04AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04AtanP1 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04AtanP1 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = q11EdgeEndpoint0082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04AtanDown ^ 2) 1 q11EdgeEndpoint0082F04AtanP1 q11EdgeEndpoint0082F04AtanP2 q11EdgeEndpoint0082F04AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082F04AtanP3_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F04AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04AtanP2 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04AtanP2 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = q11EdgeEndpoint0082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04AtanDown ^ 2) 2 q11EdgeEndpoint0082F04AtanP2 q11EdgeEndpoint0082F04AtanP3 q11EdgeEndpoint0082F04AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082F04AtanP4_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F04AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04AtanP3 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04AtanP3 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = q11EdgeEndpoint0082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04AtanDown ^ 2) 3 q11EdgeEndpoint0082F04AtanP3 q11EdgeEndpoint0082F04AtanP4 q11EdgeEndpoint0082F04AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082F04AtanP5_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F04AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04AtanP4 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04AtanP4 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = q11EdgeEndpoint0082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04AtanDown ^ 2) 4 q11EdgeEndpoint0082F04AtanP4 q11EdgeEndpoint0082F04AtanP5 q11EdgeEndpoint0082F04AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082F04AtanP6_exact : (q11EdgeEndpoint0082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F04AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082F04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F04AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanDown) := pow_two q11EdgeEndpoint0082F04AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F04AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F04AtanP5 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F04AtanP5 * (q11EdgeEndpoint0082F04AtanDown ^ 2)) = q11EdgeEndpoint0082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F04AtanDown ^ 2) 5 q11EdgeEndpoint0082F04AtanP5 q11EdgeEndpoint0082F04AtanP6 q11EdgeEndpoint0082F04AtanP5_exact hBridge19
def q11EdgeEndpoint0082F04AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F04AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F04AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F04AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082F04AtanSeries_exact : atser q11EdgeEndpoint0082F04AtanRatio = q11EdgeEndpoint0082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082F04AtanRatio q11EdgeEndpoint0082F04AtanDown q11EdgeEndpoint0082F04AtanUp q11EdgeEndpoint0082F04AtanH0 q11EdgeEndpoint0082F04AtanP6 q11EdgeEndpoint0082F04AtanSeries
    q11EdgeEndpoint0082F04AtanDown_exact q11EdgeEndpoint0082F04AtanUp_exact q11EdgeEndpoint0082F04AtanH0_exact q11EdgeEndpoint0082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F04AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F04AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F04AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanH0) - ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanH0) + ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082F04AtanUp - q11EdgeEndpoint0082F04AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanH0) + ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F04AtanUp - q11EdgeEndpoint0082F04AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082F04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082F04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanH0) - ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanH0) + ((q11EdgeEndpoint0082F04AtanDown * q11EdgeEndpoint0082F04AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F04AtanUp - q11EdgeEndpoint0082F04AtanDown)) = q11EdgeEndpoint0082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082F04AtanShifted_exact : atanS q11EdgeEndpoint0082F04AtanReduced = q11EdgeEndpoint0082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082F04AtanReduced q11EdgeEndpoint0082F04AtanRatio q11EdgeEndpoint0082F04AtanIndex q11EdgeEndpoint0082F04AtanSeries q11EdgeEndpoint0082F04AtanShifted
    q11EdgeEndpoint0082F04AtanIndex_exact q11EdgeEndpoint0082F04AtanRatio_exact q11EdgeEndpoint0082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F04AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082F04AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082F04AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082F04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082F04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082F04AtanSeries.lo) = q11EdgeEndpoint0082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082F04AtanSeries.hi) = q11EdgeEndpoint0082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082F04AtanPositive_exact : atanP q11EdgeEndpoint0082F04AtanMagnitude = q11EdgeEndpoint0082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082F04AtanMagnitude q11EdgeEndpoint0082F04AtanReduced q11EdgeEndpoint0082F04AtanShifted q11EdgeEndpoint0082F04AtanPositive
    q11EdgeEndpoint0082F04AtanReduced_exact q11EdgeEndpoint0082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082F04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F04AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F04AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F04AtanShifted.lo = q11EdgeEndpoint0082F04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F04AtanShifted.hi = q11EdgeEndpoint0082F04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082F04AtanValue_exact : atanI q11EdgeEndpoint0082F04AtanArgument = q11EdgeEndpoint0082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082F04AtanArgument q11EdgeEndpoint0082F04AtanMagnitude q11EdgeEndpoint0082F04AtanPositive q11EdgeEndpoint0082F04AtanValue
    q11EdgeEndpoint0082F04AtanMagnitude_exact q11EdgeEndpoint0082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F04AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F04AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082F04AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082F04AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082F04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082F04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082F04AtanPositive.lo) = q11EdgeEndpoint0082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082F04AtanPositive.hi) = q11EdgeEndpoint0082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082F04 : EV := ⟨⟨((7080703638679 : Rat) / 1099511627776), ((7080703638901 : Rat) / 1099511627776)⟩, ⟨((1062374807769 : Rat) / 549755813888), ((1062374807785 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082F04AtU_exact : edge q11EdgeEndpoint0082F04U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F04 := by
  refine q11Edge082_exact q11EdgeEndpoint0082F04U q11EdgeEndpoint0082Y q11EdgeEndpoint0082F04LogArgument q11EdgeEndpoint0082F04AtanArgument q11EdgeEndpoint0082F04LogValue q11EdgeEndpoint0082F04AtanValue q11EdgeEndpoint0082F04
    q11EdgeEndpoint0082F04LogArgument_exact q11EdgeEndpoint0082F04AtanArgument_exact q11EdgeEndpoint0082F04LogValue_exact q11EdgeEndpoint0082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F04U = N3.frac (8633) (1250) := by simp only [q11EdgeEndpoint0082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1250 ≤ (8633 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082F04LogValue.lo = N3.frac (1062374807769) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082F04LogValue.hi = N3.frac (1062374807785) (274877906944) := by simp only [q11EdgeEndpoint0082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1062374807769 : Int) * (549755813888 : Int) = (1062374807769 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) = N3.frac (1062374807769) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1062374807785 : Int) * (549755813888 : Int) = (1062374807785 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) = N3.frac (1062374807785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082F04AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082F04AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1062374807769 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512618993881 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) - (1 : Rat)) = N3.frac (512618993881) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8633 : Int) * (512618993881 : Int) * (687194767360000 : Int) = (4425439774174673 : Int) * 1250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) - (1 : Rat))) = N3.frac (4425439774174673) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4425439774174673 : Int) * 1 + (0 : Int) * 687194767360000) * (687194767360000 : Int) = (4425439774174673 : Int) * 687194767360000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.lo)) = N3.frac (4425439774174673) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1062374807785 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512618993897 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) - (1 : Rat)) = N3.frac (512618993897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8633 : Int) * (512618993897 : Int) * (687194767360000 : Int) = (4425439774312801 : Int) * 1250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) - (1 : Rat))) = N3.frac (4425439774312801) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (687194767360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4425439774312801 : Int) * 1 + (0 : Int) * 687194767360000) * (687194767360000 : Int) = (4425439774312801 : Int) * 687194767360000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.hi)) = N3.frac (4425439774312801) (687194767360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687194767360000 : Nat) := by decide +kernel
  have hInt79 : (7080703638679 : Int) * 687194767360000 ≤ (4425439774174673 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4425439774174673 : Int) * 1099511627776 < ((7080703638679 : Int)+1) * 687194767360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.lo))) = N3.frac (7080703638679) 1099511627776 := root129_rdn_cert (7080703638679 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687194767360000 : Nat) := by decide +kernel
  have hInt83 : ((7080703638901 : Int)-1) * 687194767360000 < (4425439774312801 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4425439774312801 : Int) * 1099511627776 ≤ (7080703638901 : Int) * 687194767360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.hi))) = N3.frac (7080703638901) 1099511627776 := root129_rup_cert (7080703638901 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082F04.g.lo = N3.frac (7080703638679) (1099511627776) := by simp only [q11EdgeEndpoint0082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7080703638679 : Int) * 1099511627776 = (7080703638679 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.lo))) = q11EdgeEndpoint0082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082F04.g.hi = N3.frac (7080703638901) (1099511627776) := by simp only [q11EdgeEndpoint0082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7080703638901 : Int) * 1099511627776 = (7080703638901 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F04AtanValue.hi))) = q11EdgeEndpoint0082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082F04.l.lo = N3.frac (1062374807769) (549755813888) := by simp only [q11EdgeEndpoint0082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1062374807769 : Int) * 549755813888 = (1062374807769 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.lo) = q11EdgeEndpoint0082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082F04.l.hi = N3.frac (1062374807785) (549755813888) := by simp only [q11EdgeEndpoint0082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1062374807785 : Int) * 549755813888 = (1062374807785 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F04LogValue.hi) = q11EdgeEndpoint0082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082F04.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082F04AtanValue.lo = q11EdgeEndpoint0082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082F04.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082F04AtanValue.hi = q11EdgeEndpoint0082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082F04_exact : edge (q11EdgeEndpoint0082X + frequencyEdge 4) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F04 := by
  rw [q11EdgeEndpoint0082F04U_exact]
  exact q11EdgeEndpoint0082F04AtU_exact

end Li2Lean.P0.Q11Data
end
