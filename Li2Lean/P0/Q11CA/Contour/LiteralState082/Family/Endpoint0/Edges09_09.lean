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

def q11EdgeEndpoint0082F00U : Rat := ((3633 : Rat) / 1250)
def q11EdgeEndpoint0082F00LogArgument : Rat := ((13198689 : Rat) / 1562500)
def q11EdgeEndpoint0082F00AtanArgument : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F00U_exact : q11EdgeEndpoint0082X + frequencyEdge 0 = q11EdgeEndpoint0082F00U := by
  have hBridge1 : q11EdgeEndpoint0082X = N3.frac (1504) (625) := by simp only [q11EdgeEndpoint0082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1504 : Int) * 2 + (1 : Int) * 625) * (1250 : Int) = (3633 : Int) * 625 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082X + frequencyEdge 0) = N3.frac (3633) (1250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeEndpoint0082F00U = N3.frac (3633) (1250) := by simp only [q11EdgeEndpoint0082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3633 : Int) * 1250 = (3633 : Int) * 1250 := by decide +kernel
  have hBridge12 : (q11EdgeEndpoint0082X + frequencyEdge 0) = q11EdgeEndpoint0082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeEndpoint0082F00LogArgument_exact : q11EdgeEndpoint0082F00U ^ 2 + q11EdgeEndpoint0082Y ^ 2 = q11EdgeEndpoint0082F00LogArgument := by
  have hBridge1 : q11EdgeEndpoint0082F00U = N3.frac (3633) (1250) := by simp only [q11EdgeEndpoint0082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3633 : Int) * (3633 : Int) * (1562500 : Int) = (13198689 : Int) * 1250 * 1250 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00U * q11EdgeEndpoint0082F00U) = N3.frac (13198689) (1562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00U ^ 2) = (q11EdgeEndpoint0082F00U * q11EdgeEndpoint0082F00U) := pow_two q11EdgeEndpoint0082F00U
  have hBridge8 : (q11EdgeEndpoint0082F00U ^ 2) = N3.frac (13198689) (1562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((13198689 : Int) * 1 + (0 : Int) * 1562500) * (1562500 : Int) = (13198689 : Int) * 1562500 * 1 := by decide +kernel
  have hBridge21 : ((q11EdgeEndpoint0082F00U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = N3.frac (13198689) (1562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeEndpoint0082F00LogArgument = N3.frac (13198689) (1562500) := by simp only [q11EdgeEndpoint0082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13198689 : Int) * 1562500 = (13198689 : Int) * 1562500 := by decide +kernel
  have hBridge26 : ((q11EdgeEndpoint0082F00U ^ 2) + (q11EdgeEndpoint0082Y ^ 2)) = q11EdgeEndpoint0082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeEndpoint0082F00AtanArgument_exact : q11EdgeEndpoint0082F00U / q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F00AtanArgument := by
  have hBridge1 : q11EdgeEndpoint0082F00U = N3.frac (3633) (1250) := by simp only [q11EdgeEndpoint0082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082Y = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge7 : q11EdgeEndpoint0082Y = (0 : Rat) := by simpa only [hBridge2, hBridge3] using N3.eq hInt4 hInt5 hInt6
  have hBridge8 : (q11EdgeEndpoint0082F00U / q11EdgeEndpoint0082Y) = (0 : Rat) := by rw [hBridge7, div_zero]
  have hBridge9 : (q11EdgeEndpoint0082F00U / q11EdgeEndpoint0082Y) = N3.frac (0) (1) := hBridge8.trans hBridge3
  have hBridge10 : q11EdgeEndpoint0082F00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (q11EdgeEndpoint0082F00U / q11EdgeEndpoint0082Y) = q11EdgeEndpoint0082F00AtanArgument := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
def q11EdgeEndpoint0082F00LogK : Int := 3
def q11EdgeEndpoint0082F00LogDown : Rat := ((1160968962151 : Rat) / 1099511627776)
def q11EdgeEndpoint0082F00LogUp : Rat := ((145121120269 : Rat) / 137438953472)
def q11EdgeEndpoint0082F00LogY : Rat := ((61457334375 : Rat) / 2260480589927)
theorem q11EdgeEndpoint0082F00LogK_exact : logRed q11EdgeEndpoint0082F00LogArgument = q11EdgeEndpoint0082F00LogK := by
  have hBridge1 : q11EdgeEndpoint0082F00LogArgument = N3.frac (13198689) (1562500) := by simp only [q11EdgeEndpoint0082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (503709 : Int) * 13198689 + (-4254911 : Int) * 1562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeEndpoint0082F00LogArgument.num = (13198689 : Int) ∧ q11EdgeEndpoint0082F00LogArgument.den = (1562500 : Nat) := N3.canonical hInt2 (503709) (-4254911) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 23 ≤ 13198689 := by decide +kernel
  have hInt6 : (13198689 : Nat) < 2 ^ (23 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13198689 = 23 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 20 ≤ 1562500 := by decide +kernel
  have hInt9 : (1562500 : Nat) < 2 ^ (20 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1562500 = 20 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13198689 : Int) * 1 * (12500000 : Int) = (13198689 : Int) * 1562500 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F00LogArgument / pow2z (3 : Int)) = N3.frac (13198689) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13198689 : Int) * 3 ≤ (4 : Int) * 12500000 := by decide +kernel
  have hBridge42 : (q11EdgeEndpoint0082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (12500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 12500000 ≤ (13198689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeEndpoint0082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (23 : Int) - 20 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeEndpoint0082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeEndpoint0082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13198689 : Int) - (Nat.log2 1562500 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeEndpoint0082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeEndpoint0082F00LogDown_exact : rdn (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK) = q11EdgeEndpoint0082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeEndpoint0082F00LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogArgument = N3.frac (13198689) (1562500) := by simp only [q11EdgeEndpoint0082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13198689 : Int) * 1 * (12500000 : Int) = (13198689 : Int) * 1562500 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK) = N3.frac (13198689) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500000 : Nat) := by decide +kernel
  have hInt17 : (1160968962151 : Int) * 12500000 ≤ (13198689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13198689 : Int) * 1099511627776 < ((1160968962151 : Int)+1) * 12500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK)) = N3.frac (1160968962151) 1099511627776 := root129_rdn_cert (1160968962151 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F00LogDown = N3.frac (1160968962151) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1160968962151 : Int) * 1099511627776 = (1160968962151 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK)) = q11EdgeEndpoint0082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F00LogUp_exact : rup (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK) = q11EdgeEndpoint0082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeEndpoint0082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeEndpoint0082F00LogK]
  have hBridge8 : pow2z q11EdgeEndpoint0082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogArgument = N3.frac (13198689) (1562500) := by simp only [q11EdgeEndpoint0082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13198689 : Int) * 1 * (12500000 : Int) = (13198689 : Int) * 1562500 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK) = N3.frac (13198689) (12500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500000 : Nat) := by decide +kernel
  have hInt17 : ((1160968962152 : Int)-1) * 12500000 < (13198689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13198689 : Int) * 1099511627776 ≤ (1160968962152 : Int) * 12500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK)) = N3.frac (1160968962152) 1099511627776 := root129_rup_cert (1160968962152 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeEndpoint0082F00LogUp = N3.frac (145121120269) (137438953472) := by simp only [q11EdgeEndpoint0082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1160968962152 : Int) * 137438953472 = (145121120269 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeEndpoint0082F00LogArgument / pow2z q11EdgeEndpoint0082F00LogK)) = q11EdgeEndpoint0082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeEndpoint0082F00LogY_exact : logCoordinate q11EdgeEndpoint0082F00LogDown = q11EdgeEndpoint0082F00LogY := by
  have hBridge1 : q11EdgeEndpoint0082F00LogDown = N3.frac (1160968962151) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1160968962151 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61457334375 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeEndpoint0082F00LogDown - (1 : Rat)) = N3.frac (61457334375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1160968962151 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260480589927 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeEndpoint0082F00LogDown + (1 : Rat)) = N3.frac (2260480589927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61457334375 : Int) * 1099511627776 * (2260480589927 : Int) = (61457334375 : Int) * 1099511627776 * (2260480589927 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeEndpoint0082F00LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F00LogDown + (1 : Rat))) = N3.frac (61457334375) (2260480589927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeEndpoint0082F00LogDown = ((q11EdgeEndpoint0082F00LogDown - (1 : Rat)) / (q11EdgeEndpoint0082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeEndpoint0082F00LogDown = N3.frac (61457334375) (2260480589927) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61457334375 : Int) * 2260480589927 = (61457334375 : Int) * 2260480589927 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeEndpoint0082F00LogDown = q11EdgeEndpoint0082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeEndpoint0082F00LogH0 : Rat := ((38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764 : Rat) / 38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139)
def q11EdgeEndpoint0082F00LogH1 : Rat := ((7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891 : Rat) / 22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673)
def q11EdgeEndpoint0082F00LogH2 : Rat := ((1468340402347819350759468919459209740708201266819276829023828108505982022304 : Rat) / 7337825554640976120847305027477375404572365972176592424428512807535525345895)
def q11EdgeEndpoint0082F00LogH3 : Rat := ((41053249093690623415355111743025094186362986892593 : Rat) / 287207524731167409424155854664598906616625791060651)
def q11EdgeEndpoint0082F00LogH4 : Rat := ((56241490507340222282284244 : Rat) / 505867477246235075452667571)
def q11EdgeEndpoint0082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F00LogP1 : Rat := ((3777003948480556640625 : Rat) / 5109772497436717933865329)
def q11EdgeEndpoint0082F00LogP2 : Rat := ((14265758826837715361987419059848785400390625 : Rat) / 26109774975560673584014168605872627874238708278241)
def q11EdgeEndpoint0082F00LogP3 : Rat := ((53881827417037404415318304501785940667195179499685764312744140625 : Rat) / 133415010084381384015405545954134098264952108585028953171427505591555006289)
def q11EdgeEndpoint0082F00LogP4 : Rat := ((203511874905498188914597383735706577652339013016764683170194984995760023593902587890625 : Rat) / 681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081)
def q11EdgeEndpoint0082F00LogP5 : Rat := ((768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625 : Rat) / 3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649)
def q11EdgeEndpoint0082F00LogP6 : Rat := ((2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625 : Rat) / 17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521)
theorem q11EdgeEndpoint0082F00LogH6_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 6 0 = q11EdgeEndpoint0082F00LogH6 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeEndpoint0082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeEndpoint0082F00LogH5_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 5 1 = q11EdgeEndpoint0082F00LogH5 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3777003948480556640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109772497436717933865329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH6)) = q11EdgeEndpoint0082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 5 0 q11EdgeEndpoint0082F00LogH6 q11EdgeEndpoint0082F00LogH5 q11EdgeEndpoint0082F00LogH6_exact hBridge32
theorem q11EdgeEndpoint0082F00LogH4_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 4 2 = q11EdgeEndpoint0082F00LogH4 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH4 = N3.frac (56241490507340222282284244) (505867477246235075452667571) := by simp only [q11EdgeEndpoint0082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56207497471803897272518619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3777003948480556640625 : Int) * (1 : Int) * (56207497471803897272518619 : Int) = (3777003948480556640625 : Int) * 5109772497436717933865329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH5) = N3.frac (3777003948480556640625) (56207497471803897272518619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56207497471803897272518619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (505867477246235075452667571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56207497471803897272518619 + (3777003948480556640625 : Int) * 9) * (505867477246235075452667571 : Int) = (56241490507340222282284244 : Int) * 9 * 56207497471803897272518619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH5)) = N3.frac (56241490507340222282284244) (505867477246235075452667571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505867477246235075452667571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (505867477246235075452667571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56241490507340222282284244 : Int) * 505867477246235075452667571 = (56241490507340222282284244 : Int) * 505867477246235075452667571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH5)) = q11EdgeEndpoint0082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 4 1 q11EdgeEndpoint0082F00LogH5 q11EdgeEndpoint0082F00LogH4 q11EdgeEndpoint0082F00LogH5_exact hBridge32
theorem q11EdgeEndpoint0082F00LogH3_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 3 3 = q11EdgeEndpoint0082F00LogH3 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH3 = N3.frac (41053249093690623415355111743025094186362986892593) (287207524731167409424155854664598906616625791060651) := by simp only [q11EdgeEndpoint0082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F00LogH4 = N3.frac (56241490507340222282284244) (505867477246235075452667571) := by simp only [q11EdgeEndpoint0082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (505867477246235075452667571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (287207524731167409424155854664598906616625791060651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3777003948480556640625 : Int) * (56241490507340222282284244 : Int) * (287207524731167409424155854664598906616625791060651 : Int) = (23602703523850640475703933796678955416445312500 : Int) * 5109772497436717933865329 * 505867477246235075452667571 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH4) = N3.frac (23602703523850640475703933796678955416445312500) (287207524731167409424155854664598906616625791060651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (287207524731167409424155854664598906616625791060651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (287207524731167409424155854664598906616625791060651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 287207524731167409424155854664598906616625791060651 + (23602703523850640475703933796678955416445312500 : Int) * 7) * (287207524731167409424155854664598906616625791060651 : Int) = (41053249093690623415355111743025094186362986892593 : Int) * 7 * 287207524731167409424155854664598906616625791060651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH4)) = N3.frac (41053249093690623415355111743025094186362986892593) (287207524731167409424155854664598906616625791060651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287207524731167409424155854664598906616625791060651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (287207524731167409424155854664598906616625791060651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41053249093690623415355111743025094186362986892593 : Int) * 287207524731167409424155854664598906616625791060651 = (41053249093690623415355111743025094186362986892593 : Int) * 287207524731167409424155854664598906616625791060651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH4)) = q11EdgeEndpoint0082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 3 2 q11EdgeEndpoint0082F00LogH4 q11EdgeEndpoint0082F00LogH3 q11EdgeEndpoint0082F00LogH4_exact hBridge32
theorem q11EdgeEndpoint0082F00LogH2_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 2 4 = q11EdgeEndpoint0082F00LogH2 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH2 = N3.frac (1468340402347819350759468919459209740708201266819276829023828108505982022304) (7337825554640976120847305027477375404572365972176592424428512807535525345895) := by simp only [q11EdgeEndpoint0082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F00LogH3 = N3.frac (41053249093690623415355111743025094186362986892593) (287207524731167409424155854664598906616625791060651) := by simp only [q11EdgeEndpoint0082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (287207524731167409424155854664598906616625791060651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1467565110928195224169461005495475080914473194435318484885702561507105069179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3777003948480556640625 : Int) * (41053249093690623415355111743025094186362986892593 : Int) * (1467565110928195224169461005495475080914473194435318484885702561507105069179 : Int) = (155058283924825318001582792746931958745614476791668827625109399775390625 : Int) * 5109772497436717933865329 * 287207524731167409424155854664598906616625791060651 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH3) = N3.frac (155058283924825318001582792746931958745614476791668827625109399775390625) (1467565110928195224169461005495475080914473194435318484885702561507105069179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1467565110928195224169461005495475080914473194435318484885702561507105069179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7337825554640976120847305027477375404572365972176592424428512807535525345895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1467565110928195224169461005495475080914473194435318484885702561507105069179 + (155058283924825318001582792746931958745614476791668827625109399775390625 : Int) * 5) * (7337825554640976120847305027477375404572365972176592424428512807535525345895 : Int) = (1468340402347819350759468919459209740708201266819276829023828108505982022304 : Int) * 5 * 1467565110928195224169461005495475080914473194435318484885702561507105069179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH3)) = N3.frac (1468340402347819350759468919459209740708201266819276829023828108505982022304) (7337825554640976120847305027477375404572365972176592424428512807535525345895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7337825554640976120847305027477375404572365972176592424428512807535525345895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7337825554640976120847305027477375404572365972176592424428512807535525345895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1468340402347819350759468919459209740708201266819276829023828108505982022304 : Int) * 7337825554640976120847305027477375404572365972176592424428512807535525345895 = (1468340402347819350759468919459209740708201266819276829023828108505982022304 : Int) * 7337825554640976120847305027477375404572365972176592424428512807535525345895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH3)) = q11EdgeEndpoint0082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 2 3 q11EdgeEndpoint0082F00LogH3 q11EdgeEndpoint0082F00LogH2 q11EdgeEndpoint0082F00LogH3_exact hBridge32
theorem q11EdgeEndpoint0082F00LogH1_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 1 5 = q11EdgeEndpoint0082F00LogH1 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH1 = N3.frac (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891) (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673) := by simp only [q11EdgeEndpoint0082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F00LogH2 = N3.frac (1468340402347819350759468919459209740708201266819276829023828108505982022304) (7337825554640976120847305027477375404572365972176592424428512807535525345895) := by simp only [q11EdgeEndpoint0082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7337825554640976120847305027477375404572365972176592424428512807535525345895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7498923842018558101365265292788887323585045778783694279055012703094951825701984972435056609414594891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3777003948480556640625 : Int) * (1468340402347819350759468919459209740708201266819276829023828108505982022304 : Int) * (7498923842018558101365265292788887323585045778783694279055012703094951825701984972435056609414594891 : Int) = (1109185499476248577611107967435213628391869805093404098979392140769611962752062952909410812500000 : Int) * 5109772497436717933865329 * 7337825554640976120847305027477375404572365972176592424428512807535525345895 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH2) = N3.frac (1109185499476248577611107967435213628391869805093404098979392140769611962752062952909410812500000) (7498923842018558101365265292788887323585045778783694279055012703094951825701984972435056609414594891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7498923842018558101365265292788887323585045778783694279055012703094951825701984972435056609414594891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7498923842018558101365265292788887323585045778783694279055012703094951825701984972435056609414594891 + (1109185499476248577611107967435213628391869805093404098979392140769611962752062952909410812500000 : Int) * 3) * (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 : Int) = (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891 : Int) * 3 * 7498923842018558101365265292788887323585045778783694279055012703094951825701984972435056609414594891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH2)) = N3.frac (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891) (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891 : Int) * 22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 = (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891 : Int) * 22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH2)) = q11EdgeEndpoint0082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 1 4 q11EdgeEndpoint0082F00LogH2 q11EdgeEndpoint0082F00LogH1 q11EdgeEndpoint0082F00LogH2_exact hBridge32
theorem q11EdgeEndpoint0082F00LogH0_exact : hsum (q11EdgeEndpoint0082F00LogY ^ 2) 0 6 = q11EdgeEndpoint0082F00LogH0 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge8 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeEndpoint0082F00LogH0 = N3.frac (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764) (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139) := by simp only [q11EdgeEndpoint0082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeEndpoint0082F00LogH1 = N3.frac (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891) (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673) := by simp only [q11EdgeEndpoint0082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3777003948480556640625 : Int) * (7502251398516986847098098616691192964470221388198974491351950879517260661590241161293784841852094891 : Int) * (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) = (9445344384897479131916374041591582441565309718563670612183511176690975827390753909905000466097619352556539763979228515625 : Int) * 5109772497436717933865329 * 22496771526055674304095795878366661970755137336351082837165038109284855477105954917305169828243784673 := by decide +kernel
  have hBridge23 : ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH1) = N3.frac (9445344384897479131916374041591582441565309718563670612183511176690975827390753909905000466097619352556539763979228515625) (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 + (9445344384897479131916374041591582441565309718563670612183511176690975827390753909905000466097619352556539763979228515625 : Int) * 1) * (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) = (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764 : Int) * 1 * 38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH1)) = N3.frac (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764) (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764 : Int) * 38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 = (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764 : Int) * 38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeEndpoint0082F00LogY ^ 2) * q11EdgeEndpoint0082F00LogH1)) = q11EdgeEndpoint0082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 0 5 q11EdgeEndpoint0082F00LogH1 q11EdgeEndpoint0082F00LogH0 q11EdgeEndpoint0082F00LogH1_exact hBridge32
theorem q11EdgeEndpoint0082F00LogP0_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F00LogP0 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F00LogP1_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F00LogP1 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP1 = N3.frac (3777003948480556640625) (5109772497436717933865329) := by simp only [q11EdgeEndpoint0082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge10 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3777003948480556640625 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 1 * 5109772497436717933865329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogP0 * (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3777003948480556640625 : Int) * 5109772497436717933865329 = (3777003948480556640625 : Int) * 5109772497436717933865329 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00LogP0 * (q11EdgeEndpoint0082F00LogY ^ 2)) = q11EdgeEndpoint0082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 0 q11EdgeEndpoint0082F00LogP0 q11EdgeEndpoint0082F00LogP1 q11EdgeEndpoint0082F00LogP0_exact hBridge19
theorem q11EdgeEndpoint0082F00LogP2_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F00LogP2 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP2 = N3.frac (14265758826837715361987419059848785400390625) (26109774975560673584014168605872627874238708278241) := by simp only [q11EdgeEndpoint0082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00LogP1 = N3.frac (3777003948480556640625) (5109772497436717933865329) := by simp only [q11EdgeEndpoint0082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge10 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge9.trans hBridge8
  have hInt11 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26109774975560673584014168605872627874238708278241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3777003948480556640625 : Int) * (3777003948480556640625 : Int) * (26109774975560673584014168605872627874238708278241 : Int) = (14265758826837715361987419059848785400390625 : Int) * 5109772497436717933865329 * 5109772497436717933865329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogP1 * (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (14265758826837715361987419059848785400390625) (26109774975560673584014168605872627874238708278241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26109774975560673584014168605872627874238708278241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26109774975560673584014168605872627874238708278241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14265758826837715361987419059848785400390625 : Int) * 26109774975560673584014168605872627874238708278241 = (14265758826837715361987419059848785400390625 : Int) * 26109774975560673584014168605872627874238708278241 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00LogP1 * (q11EdgeEndpoint0082F00LogY ^ 2)) = q11EdgeEndpoint0082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 1 q11EdgeEndpoint0082F00LogP1 q11EdgeEndpoint0082F00LogP2 q11EdgeEndpoint0082F00LogP1_exact hBridge19
theorem q11EdgeEndpoint0082F00LogP3_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F00LogP3 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP3 = N3.frac (53881827417037404415318304501785940667195179499685764312744140625) (133415010084381384015405545954134098264952108585028953171427505591555006289) := by simp only [q11EdgeEndpoint0082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00LogP2 = N3.frac (14265758826837715361987419059848785400390625) (26109774975560673584014168605872627874238708278241) := by simp only [q11EdgeEndpoint0082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge10 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge9.trans hBridge8
  have hInt11 : (26109774975560673584014168605872627874238708278241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (133415010084381384015405545954134098264952108585028953171427505591555006289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14265758826837715361987419059848785400390625 : Int) * (3777003948480556640625 : Int) * (133415010084381384015405545954134098264952108585028953171427505591555006289 : Int) = (53881827417037404415318304501785940667195179499685764312744140625 : Int) * 26109774975560673584014168605872627874238708278241 * 5109772497436717933865329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogP2 * (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (53881827417037404415318304501785940667195179499685764312744140625) (133415010084381384015405545954134098264952108585028953171427505591555006289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133415010084381384015405545954134098264952108585028953171427505591555006289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133415010084381384015405545954134098264952108585028953171427505591555006289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53881827417037404415318304501785940667195179499685764312744140625 : Int) * 133415010084381384015405545954134098264952108585028953171427505591555006289 = (53881827417037404415318304501785940667195179499685764312744140625 : Int) * 133415010084381384015405545954134098264952108585028953171427505591555006289 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00LogP2 * (q11EdgeEndpoint0082F00LogY ^ 2)) = q11EdgeEndpoint0082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 2 q11EdgeEndpoint0082F00LogP2 q11EdgeEndpoint0082F00LogP3 q11EdgeEndpoint0082F00LogP2_exact hBridge19
theorem q11EdgeEndpoint0082F00LogP4_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F00LogP4 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP4 = N3.frac (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625) (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081) := by simp only [q11EdgeEndpoint0082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00LogP3 = N3.frac (53881827417037404415318304501785940667195179499685764312744140625) (133415010084381384015405545954134098264952108585028953171427505591555006289) := by simp only [q11EdgeEndpoint0082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge10 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge9.trans hBridge8
  have hInt11 : (133415010084381384015405545954134098264952108585028953171427505591555006289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53881827417037404415318304501785940667195179499685764312744140625 : Int) * (3777003948480556640625 : Int) * (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 : Int) = (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625 : Int) * 133415010084381384015405545954134098264952108585028953171427505591555006289 * 5109772497436717933865329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogP3 * (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625) (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625 : Int) * 681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 = (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625 : Int) * 681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00LogP3 * (q11EdgeEndpoint0082F00LogY ^ 2)) = q11EdgeEndpoint0082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 3 q11EdgeEndpoint0082F00LogP3 q11EdgeEndpoint0082F00LogP4 q11EdgeEndpoint0082F00LogP3_exact hBridge19
theorem q11EdgeEndpoint0082F00LogP5_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F00LogP5 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP5 = N3.frac (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625) (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649) := by simp only [q11EdgeEndpoint0082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00LogP4 = N3.frac (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625) (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081) := by simp only [q11EdgeEndpoint0082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge10 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge9.trans hBridge8
  have hInt11 : (681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (203511874905498188914597383735706577652339013016764683170194984995760023593902587890625 : Int) * (3777003948480556640625 : Int) * (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 : Int) = (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625 : Int) * 681720349274414372851387753889898847598640525343972207186819336644995620518362270221368782674054081 * 5109772497436717933865329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogP4 * (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625) (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625 : Int) * 3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 = (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625 : Int) * 3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00LogP4 * (q11EdgeEndpoint0082F00LogY ^ 2)) = q11EdgeEndpoint0082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 4 q11EdgeEndpoint0082F00LogP4 q11EdgeEndpoint0082F00LogP5 q11EdgeEndpoint0082F00LogP4_exact hBridge19
theorem q11EdgeEndpoint0082F00LogP6_exact : (q11EdgeEndpoint0082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F00LogP6 := by
  have hBridge1 : q11EdgeEndpoint0082F00LogP6 = N3.frac (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625) (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521) := by simp only [q11EdgeEndpoint0082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00LogP5 = N3.frac (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625) (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649) := by simp only [q11EdgeEndpoint0082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge10 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge9.trans hBridge8
  have hInt11 : (3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (768665155080747769369165602207055266114898189416067333789760197209197749490527939997264184057712554931640625 : Int) * (3777003948480556640625 : Int) * (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 : Int) = (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625 : Int) * 3483435891665355970586597295923638988476955698980413232747532850783832486026973243806141281906049190712936195327091116857649 * 5109772497436717933865329 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00LogP5 * (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625) (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625 : Int) * 17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 = (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625 : Int) * 17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00LogP5 * (q11EdgeEndpoint0082F00LogY ^ 2)) = q11EdgeEndpoint0082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00LogY ^ 2) 5 q11EdgeEndpoint0082F00LogP5 q11EdgeEndpoint0082F00LogP6 q11EdgeEndpoint0082F00LogP5_exact hBridge19
def q11EdgeEndpoint0082F00LogPositive : QI := ⟨((2346171340733 : Rat) / 1099511627776), ((2346171340735 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082F00LogPositive_exact : logPos q11EdgeEndpoint0082F00LogArgument q11EdgeEndpoint0082F00LogK = q11EdgeEndpoint0082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeEndpoint0082F00LogArgument q11EdgeEndpoint0082F00LogK q11EdgeEndpoint0082F00LogDown q11EdgeEndpoint0082F00LogUp q11EdgeEndpoint0082F00LogY q11EdgeEndpoint0082F00LogH0 q11EdgeEndpoint0082F00LogP6 q11EdgeEndpoint0082F00LogPositive
    q11EdgeEndpoint0082F00LogDown_exact q11EdgeEndpoint0082F00LogUp_exact q11EdgeEndpoint0082F00LogY_exact q11EdgeEndpoint0082F00LogH0_exact q11EdgeEndpoint0082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00LogDown = N3.frac (1160968962151) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F00LogUp = N3.frac (145121120269) (137438953472) := by simp only [q11EdgeEndpoint0082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F00LogY = N3.frac (61457334375) (2260480589927) := by simp only [q11EdgeEndpoint0082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F00LogH0 = N3.frac (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764) (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139) := by simp only [q11EdgeEndpoint0082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeEndpoint0082F00LogP6 = N3.frac (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625) (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521) := by simp only [q11EdgeEndpoint0082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1160968962151 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeEndpoint0082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2260480589927 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2260480589927 ≤ (61457334375 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeEndpoint0082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61457334375 : Int) * (38327240152703813155584486629201620455688077998503109230835044869798848322124096435777459101432638717194854688361981513949764 : Int) * (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) = (2355490013735644305440279693333560627637062080255086333476578413031356160322688304898321017084632719181215246612198718940379373100337500 : Int) * 2260480589927 * 38317794808318915676452570255160028873246512688784545560222861358622157346296705681867554100966541097842298148598002285434139 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0) = N3.frac (2355490013735644305440279693333560627637062080255086333476578413031356160322688304898321017084632719181215246612198718940379373100337500) (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2355490013735644305440279693333560627637062080255086333476578413031356160322688304898321017084632719181215246612198718940379373100337500 : Int) * (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) = (4710980027471288610880559386667121255274124160510172666953156826062712320645376609796642034169265438362430493224397437880758746200675000 : Int) * 1 * 86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) = N3.frac (4710980027471288610880559386667121255274124160510172666953156826062712320645376609796642034169265438362430493224397437880758746200675000) (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40235571001346748818776936767316623463100230401769913680236281270218391691550592830896106758755442280379631757794411682770357747915004244092731131174370920128967 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61457334375 : Int) * (2903251325799403728390630747662853750826088647400429003527438315157206192133628588820452344487765827807379537262022495269775390625 : Int) * (40235571001346748818776936767316623463100230401769913680236281270218391691550592830896106758755442280379631757794411682770357747915004244092731131174370920128967 : Int) = (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * 2260480589927 * 17799564915815586391578560103407859100727338745307699991639274978073604589079867288707370440562411696063573725093146039666793780702483355578829551521 := by decide +kernel
  have hBridge31 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) = N3.frac (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375) (40235571001346748818776936767316623463100230401769913680236281270218391691550592830896106758755442280379631757794411682770357747915004244092731131174370920128967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2260480589927 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (61457334375 : Int) * (61457334375 : Int) * (5109772497436717933865329 : Int) = (3777003948480556640625 : Int) * 2260480589927 * 2260480589927 := by decide +kernel
  have hBridge36 : (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) = N3.frac (3777003948480556640625) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeEndpoint0082F00LogY ^ 2) = (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogY) := pow_two q11EdgeEndpoint0082F00LogY
  have hBridge38 : (q11EdgeEndpoint0082F00LogY ^ 2) = N3.frac (3777003948480556640625) (5109772497436717933865329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5109772497436717933865329 - (3777003948480556640625 : Int) * 1) * (5109772497436717933865329 : Int) = (5105995493488237377224704 : Int) * 1 * 5109772497436717933865329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2)) = N3.frac (5105995493488237377224704) (5109772497436717933865329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40235571001346748818776936767316623463100230401769913680236281270218391691550592830896106758755442280379631757794411682770357747915004244092731131174370920128967 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5109772497436717933865329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (40205829968723928309646653042227177354366656720682132125136013573207868513194264878346826723092370202482501106252093004268493643091663999037519932353904054894592 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5105995493488237377224704 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * 5109772497436717933865329 * (40205829968723928309646653042227177354366656720682132125136013573207868513194264878346826723092370202482501106252093004268493643091663999037519932353904054894592 : Int) = (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * 40235571001346748818776936767316623463100230401769913680236281270218391691550592830896106758755442280379631757794411682770357747915004244092731131174370920128967 * (5105995493488237377224704 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))) = N3.frac (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375) (40205829968723928309646653042227177354366656720682132125136013573207868513194264878346826723092370202482501106252093004268493643091663999037519932353904054894592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (40205829968723928309646653042227177354366656720682132125136013573207868513194264878346826723092370202482501106252093004268493643091663999037519932353904054894592 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * (20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 : Int) = (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * 1 * 40205829968723928309646653042227177354366656720682132125136013573207868513194264878346826723092370202482501106252093004268493643091663999037519932353904054894592 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2)))) = N3.frac (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375) (20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeEndpoint0082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeEndpoint0082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeEndpoint0082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeEndpoint0082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((145121120269 : Int) * 1099511627776 - (1160968962151 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeEndpoint0082F00LogUp - q11EdgeEndpoint0082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1160968962151 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1160968962151 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1160968962151 : Int) = (1 : Int) * 1099511627776 * (1160968962151 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeEndpoint0082F00LogUp - q11EdgeEndpoint0082F00LogDown) / q11EdgeEndpoint0082F00LogDown) = N3.frac (1) (1160968962151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4710980027471288610880559386667121255274124160510172666953156826062712320645376609796642034169265438362430493224397437880758746200675000 : Int) * 20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 - (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * 86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853) * (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) = (12027121395090746181451769507412709705761713437423497634336109150802511839405632795405342034674046546131688098795859169600369873818953483940848783327220220021875 : Int) * 86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 * 20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) = N3.frac (12027121395090746181451769507412709705761713437423497634336109150802511839405632795405342034674046546131688098795859169600369873818953483940848783327220220021875) (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeEndpoint0082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((12027121395090746181451769507412709705761713437423497634336109150802511839405632795405342034674046546131688098795859169600369873818953483940848783327220220021875 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256) * (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 : Int) = (224999581907193297778444929400072275084583586763437494153906697833245881577997329108860439598420230234893394936257841365067811497407550848568531311047892801703820416484505637903 : Int) * 221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogK : Rat) * L2.lo)) = N3.frac (224999581907193297778444929400072275084583586763437494153906697833245881577997329108860439598420230234893394936257841365067811497407550848568531311047892801703820416484505637903) (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4710980027471288610880559386667121255274124160510172666953156826062712320645376609796642034169265438362430493224397437880758746200675000 : Int) * 20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 + (178426087504316019111324674476272252731241862476679639788233831021803051640776906865197926573937312576256797314044888480566442012786865234375 : Int) * 86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853) * (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) = (12027121395090746185377143432507662126210856275901487194423430125289463914746777077885009170771138497166042483422480046278019414727941030513310507608531255178125 : Int) * 86616631413010480395460474273019554983186630110439180504573182349530146946050194088524661481233434941739248345756232114151856766025317853 * 20102914984361964154823326521113588677183328360341066062568006786603934256597132439173413361546185101241250553126046502134246821545831999518759966176952027447296 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) = N3.frac (12027121395090746185377143432507662126210856275901487194423430125289463914746777077885009170771138497166042483422480046278019414727941030513310507608531255178125) (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1160968962151 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((12027121395090746185377143432507662126210856275901487194423430125289463914746777077885009170771138497166042483422480046278019414727941030513310507608531255178125 : Int) * 1160968962151 + (1 : Int) * 221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256) * (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) = (12027121395281218172171929368995983090748849678177972522392088121303125404221273805999881419083287463541143166080535079624397714794996218270241100420890902147981 : Int) * 221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 * 1160968962151 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogUp - q11EdgeEndpoint0082F00LogDown) / q11EdgeEndpoint0082F00LogDown)) = N3.frac (12027121395281218172171929368995983090748849678177972522392088121303125404221273805999881419083287463541143166080535079624397714794996218270241100420890902147981) (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeEndpoint0082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((12027121395281218172171929368995983090748849678177972522392088121303125404221273805999881419083287463541143166080535079624397714794996218270241100420890902147981 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256) * (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 : Int) = (224999581907284121901533554381030840892925712663682790305260070791616027730913467392853430671493114931807198851384498859786834777183743641890056151500412761206147896268440906737 : Int) * 221132064827981605703056591732249475449016611963751726688248074652643276822568456830907546977008036113653756084386511523476715037004151994706359627946472301920256 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogUp - q11EdgeEndpoint0082F00LogDown) / q11EdgeEndpoint0082F00LogDown)) + ((q11EdgeEndpoint0082F00LogK : Rat) * L2.hi)) = N3.frac (224999581907284121901533554381030840892925712663682790305260070791616027730913467392853430671493114931807198851384498859786834777183743641890056151500412761206147896268440906737) (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2346171340733 : Int) * 105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 ≤ (224999581907193297778444929400072275084583586763437494153906697833245881577997329108860439598420230234893394936257841365067811497407550848568531311047892801703820416484505637903 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (224999581907193297778444929400072275084583586763437494153906697833245881577997329108860439598420230234893394936257841365067811497407550848568531311047892801703820416484505637903 : Int) * 1099511627776 < ((2346171340733 : Int)+1) * 105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogK : Rat) * L2.lo))) = N3.frac (2346171340733) 1099511627776 := root129_rdn_cert (2346171340733 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2346171340735 : Int)-1) * 105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 < (224999581907284121901533554381030840892925712663682790305260070791616027730913467392853430671493114931807198851384498859786834777183743641890056151500412761206147896268440906737 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (224999581907284121901533554381030840892925712663682790305260070791616027730913467392853430671493114931807198851384498859786834777183743641890056151500412761206147896268440906737 : Int) * 1099511627776 ≤ (2346171340735 : Int) * 105443985380163958407905860773205507015713029844165671676754033399888647471698978820279859055046098763300779382889991533029897230627132413247279943440662528000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogUp - q11EdgeEndpoint0082F00LogDown) / q11EdgeEndpoint0082F00LogDown)) + ((q11EdgeEndpoint0082F00LogK : Rat) * L2.hi))) = N3.frac (2346171340735) 1099511627776 := root129_rup_cert (2346171340735 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeEndpoint0082F00LogPositive.lo = N3.frac (2346171340733) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeEndpoint0082F00LogPositive.hi = N3.frac (2346171340735) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2346171340733 : Int) * 1099511627776 = (2346171340733 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) - ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogK : Rat) * L2.lo))) = q11EdgeEndpoint0082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2346171340735 : Int) * 1099511627776 = (2346171340735 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogH0)) + ((2 : Rat) * ((q11EdgeEndpoint0082F00LogY * q11EdgeEndpoint0082F00LogP6) / ((1 : Rat) - (q11EdgeEndpoint0082F00LogY ^ 2))))) + ((q11EdgeEndpoint0082F00LogUp - q11EdgeEndpoint0082F00LogDown) / q11EdgeEndpoint0082F00LogDown)) + ((q11EdgeEndpoint0082F00LogK : Rat) * L2.hi))) = q11EdgeEndpoint0082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeEndpoint0082F00LogValue : QI := ⟨((2346171340733 : Rat) / 1099511627776), ((2346171340735 : Rat) / 1099511627776)⟩
theorem q11EdgeEndpoint0082F00LogValue_exact : logI q11EdgeEndpoint0082F00LogArgument = q11EdgeEndpoint0082F00LogValue := by
  refine q11LogI082_exact q11EdgeEndpoint0082F00LogArgument q11EdgeEndpoint0082F00LogK q11EdgeEndpoint0082F00LogPositive q11EdgeEndpoint0082F00LogValue q11EdgeEndpoint0082F00LogK_exact q11EdgeEndpoint0082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00LogArgument = N3.frac (13198689) (1562500) := by simp only [q11EdgeEndpoint0082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562500 < (13198689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeEndpoint0082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F00LogPositive.lo = N3.frac (2346171340733) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F00LogPositive.hi = N3.frac (2346171340735) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F00LogValue.lo = N3.frac (2346171340733) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F00LogValue.hi = N3.frac (2346171340735) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2346171340733 : Int) * 1099511627776 = (2346171340733 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F00LogPositive.lo = q11EdgeEndpoint0082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2346171340735 : Int) * 1099511627776 = (2346171340735 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F00LogPositive.hi = q11EdgeEndpoint0082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeEndpoint0082F00AtanMagnitude : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanReduced : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanRatio : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanDown : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanUp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanIndex : Nat := 0
theorem q11EdgeEndpoint0082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeEndpoint0082F00AtanArgument = q11EdgeEndpoint0082F00AtanMagnitude := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeEndpoint0082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F00AtanArgument = q11EdgeEndpoint0082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F00AtanReduced_exact : q11AtanPArg082 q11EdgeEndpoint0082F00AtanMagnitude = q11EdgeEndpoint0082F00AtanReduced := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge6 : q11EdgeEndpoint0082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeEndpoint0082F00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge11 : q11EdgeEndpoint0082F00AtanMagnitude = q11EdgeEndpoint0082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeEndpoint0082F00AtanIndex_exact : atIdx q11EdgeEndpoint0082F00AtanReduced = q11EdgeEndpoint0082F00AtanIndex := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hBridge13 : q11EdgeEndpoint0082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeEndpoint0082F00AtanIndex]
theorem q11EdgeEndpoint0082F00AtanRatio_exact : (q11EdgeEndpoint0082F00AtanReduced - (q11EdgeEndpoint0082F00AtanIndex : Rat) / 4) / (1 + q11EdgeEndpoint0082F00AtanReduced * ((q11EdgeEndpoint0082F00AtanIndex : Rat) / 4)) = q11EdgeEndpoint0082F00AtanRatio := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanReduced = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeEndpoint0082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeEndpoint0082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeEndpoint0082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F00AtanReduced - ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeEndpoint0082F00AtanReduced * ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeEndpoint0082F00AtanReduced * ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F00AtanReduced - ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F00AtanReduced * ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeEndpoint0082F00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F00AtanReduced - ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeEndpoint0082F00AtanReduced * ((q11EdgeEndpoint0082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeEndpoint0082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeEndpoint0082F00AtanDown_exact : rdn q11EdgeEndpoint0082F00AtanRatio = q11EdgeEndpoint0082F00AtanDown := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge5 : (rdn q11EdgeEndpoint0082F00AtanRatio) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeEndpoint0082F00AtanRatio) = q11EdgeEndpoint0082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeEndpoint0082F00AtanUp_exact : rup q11EdgeEndpoint0082F00AtanRatio = q11EdgeEndpoint0082F00AtanUp := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanRatio = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1 : Nat) := by decide +kernel
  have hInt3 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge5 : (rup q11EdgeEndpoint0082F00AtanRatio) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeEndpoint0082F00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeEndpoint0082F00AtanRatio) = q11EdgeEndpoint0082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeEndpoint0082F00AtanH0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanH1 : Rat := ((1 : Rat) / 3)
def q11EdgeEndpoint0082F00AtanH2 : Rat := ((1 : Rat) / 5)
def q11EdgeEndpoint0082F00AtanH3 : Rat := ((1 : Rat) / 7)
def q11EdgeEndpoint0082F00AtanH4 : Rat := ((1 : Rat) / 9)
def q11EdgeEndpoint0082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeEndpoint0082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP1 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP2 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP3 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP4 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP5 : Rat := ((0 : Rat) / 1)
def q11EdgeEndpoint0082F00AtanP6 : Rat := ((0 : Rat) / 1)
theorem q11EdgeEndpoint0082F00AtanH6_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 6 0 = q11EdgeEndpoint0082F00AtanH6 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeEndpoint0082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeEndpoint0082F00AtanH5_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 5 1 = q11EdgeEndpoint0082F00AtanH5 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH6)) = q11EdgeEndpoint0082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F00AtanDown ^ 2) 5 0 q11EdgeEndpoint0082F00AtanH6 q11EdgeEndpoint0082F00AtanH5 q11EdgeEndpoint0082F00AtanH6_exact hBridge33
theorem q11EdgeEndpoint0082F00AtanH4_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 4 2 = q11EdgeEndpoint0082F00AtanH4 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeEndpoint0082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH5) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 9) * (9 : Int) = (1 : Int) * 9 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH5)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 9 = (1 : Int) * 9 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH5)) = q11EdgeEndpoint0082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F00AtanDown ^ 2) 4 1 q11EdgeEndpoint0082F00AtanH5 q11EdgeEndpoint0082F00AtanH4 q11EdgeEndpoint0082F00AtanH5_exact hBridge33
theorem q11EdgeEndpoint0082F00AtanH3_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 3 3 = q11EdgeEndpoint0082F00AtanH3 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F00AtanH4 = N3.frac (1) (9) := by simp only [q11EdgeEndpoint0082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 9 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH4) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 7) * (7 : Int) = (1 : Int) * 7 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH4)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 7 = (1 : Int) * 7 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH4)) = q11EdgeEndpoint0082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F00AtanDown ^ 2) 3 2 q11EdgeEndpoint0082F00AtanH4 q11EdgeEndpoint0082F00AtanH3 q11EdgeEndpoint0082F00AtanH4_exact hBridge33
theorem q11EdgeEndpoint0082F00AtanH2_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 2 4 = q11EdgeEndpoint0082F00AtanH2 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F00AtanH3 = N3.frac (1) (7) := by simp only [q11EdgeEndpoint0082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 7 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH3) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 5) * (5 : Int) = (1 : Int) * 5 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH3)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 5 = (1 : Int) * 5 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH3)) = q11EdgeEndpoint0082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F00AtanDown ^ 2) 2 3 q11EdgeEndpoint0082F00AtanH3 q11EdgeEndpoint0082F00AtanH2 q11EdgeEndpoint0082F00AtanH3_exact hBridge33
theorem q11EdgeEndpoint0082F00AtanH1_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 1 5 = q11EdgeEndpoint0082F00AtanH1 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F00AtanH2 = N3.frac (1) (5) := by simp only [q11EdgeEndpoint0082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 5 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH2) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 3) * (3 : Int) = (1 : Int) * 3 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH2)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 3 = (1 : Int) * 3 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH2)) = q11EdgeEndpoint0082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F00AtanDown ^ 2) 1 4 q11EdgeEndpoint0082F00AtanH2 q11EdgeEndpoint0082F00AtanH1 q11EdgeEndpoint0082F00AtanH2_exact hBridge33
theorem q11EdgeEndpoint0082F00AtanH0_exact : hsum (-q11EdgeEndpoint0082F00AtanDown ^ 2) 0 6 = q11EdgeEndpoint0082F00AtanH0 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge6 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (0) (1))
  have hBridge10 : q11EdgeEndpoint0082F00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeEndpoint0082F00AtanH1 = N3.frac (1) (3) := by simp only [q11EdgeEndpoint0082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 3 := by decide +kernel
  have hBridge24 : ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH1) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH1)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeEndpoint0082F00AtanDown ^ 2)) * q11EdgeEndpoint0082F00AtanH1)) = q11EdgeEndpoint0082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeEndpoint0082F00AtanDown ^ 2) 0 5 q11EdgeEndpoint0082F00AtanH1 q11EdgeEndpoint0082F00AtanH0 q11EdgeEndpoint0082F00AtanH1_exact hBridge33
theorem q11EdgeEndpoint0082F00AtanP0_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeEndpoint0082F00AtanP0 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeEndpoint0082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeEndpoint0082F00AtanP1_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeEndpoint0082F00AtanP1 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00AtanP0 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00AtanP0 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = q11EdgeEndpoint0082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00AtanDown ^ 2) 0 q11EdgeEndpoint0082F00AtanP0 q11EdgeEndpoint0082F00AtanP1 q11EdgeEndpoint0082F00AtanP0_exact hBridge19
theorem q11EdgeEndpoint0082F00AtanP2_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeEndpoint0082F00AtanP2 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00AtanP1 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00AtanP1 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00AtanP1 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = q11EdgeEndpoint0082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00AtanDown ^ 2) 1 q11EdgeEndpoint0082F00AtanP1 q11EdgeEndpoint0082F00AtanP2 q11EdgeEndpoint0082F00AtanP1_exact hBridge19
theorem q11EdgeEndpoint0082F00AtanP3_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeEndpoint0082F00AtanP3 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00AtanP2 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00AtanP2 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00AtanP2 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = q11EdgeEndpoint0082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00AtanDown ^ 2) 2 q11EdgeEndpoint0082F00AtanP2 q11EdgeEndpoint0082F00AtanP3 q11EdgeEndpoint0082F00AtanP2_exact hBridge19
theorem q11EdgeEndpoint0082F00AtanP4_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeEndpoint0082F00AtanP4 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00AtanP3 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00AtanP3 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00AtanP3 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = q11EdgeEndpoint0082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00AtanDown ^ 2) 3 q11EdgeEndpoint0082F00AtanP3 q11EdgeEndpoint0082F00AtanP4 q11EdgeEndpoint0082F00AtanP3_exact hBridge19
theorem q11EdgeEndpoint0082F00AtanP5_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeEndpoint0082F00AtanP5 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00AtanP4 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00AtanP4 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00AtanP4 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = q11EdgeEndpoint0082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00AtanDown ^ 2) 4 q11EdgeEndpoint0082F00AtanP4 q11EdgeEndpoint0082F00AtanP5 q11EdgeEndpoint0082F00AtanP4_exact hBridge19
theorem q11EdgeEndpoint0082F00AtanP6_exact : (q11EdgeEndpoint0082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeEndpoint0082F00AtanP6 := by
  have hBridge1 : q11EdgeEndpoint0082F00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeEndpoint0082F00AtanP5 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge8 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanDown) := pow_two q11EdgeEndpoint0082F00AtanDown
  have hBridge10 : (q11EdgeEndpoint0082F00AtanDown ^ 2) = N3.frac (0) (1) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : (q11EdgeEndpoint0082F00AtanP5 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (q11EdgeEndpoint0082F00AtanP5 * (q11EdgeEndpoint0082F00AtanDown ^ 2)) = q11EdgeEndpoint0082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeEndpoint0082F00AtanDown ^ 2) 5 q11EdgeEndpoint0082F00AtanP5 q11EdgeEndpoint0082F00AtanP6 q11EdgeEndpoint0082F00AtanP5_exact hBridge19
def q11EdgeEndpoint0082F00AtanSeries : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F00AtanShifted : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F00AtanPositive : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
def q11EdgeEndpoint0082F00AtanValue : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082F00AtanSeries_exact : atser q11EdgeEndpoint0082F00AtanRatio = q11EdgeEndpoint0082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeEndpoint0082F00AtanRatio q11EdgeEndpoint0082F00AtanDown q11EdgeEndpoint0082F00AtanUp q11EdgeEndpoint0082F00AtanH0 q11EdgeEndpoint0082F00AtanP6 q11EdgeEndpoint0082F00AtanSeries
    q11EdgeEndpoint0082F00AtanDown_exact q11EdgeEndpoint0082F00AtanUp_exact q11EdgeEndpoint0082F00AtanH0_exact q11EdgeEndpoint0082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00AtanDown = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F00AtanUp = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeEndpoint0082F00AtanH0 = N3.frac (1) (1) := by simp only [q11EdgeEndpoint0082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeEndpoint0082F00AtanP6 = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeEndpoint0082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * (1 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanH0) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge21 : (q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (13 : Int) := by decide +kernel
  have hBridge28 : ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) / (13 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanH0) - ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt37 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanH0) + ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) / (13 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((0 : Int) * 1 - (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge43 : (q11EdgeEndpoint0082F00AtanUp - q11EdgeEndpoint0082F00AtanDown) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt47 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge48 : (((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanH0) + ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F00AtanUp - q11EdgeEndpoint0082F00AtanDown)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeEndpoint0082F00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge52 : q11EdgeEndpoint0082F00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge56 : ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanH0) - ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) / (13 : Rat))) = q11EdgeEndpoint0082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge60 : (((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanH0) + ((q11EdgeEndpoint0082F00AtanDown * q11EdgeEndpoint0082F00AtanP6) / (13 : Rat))) + (q11EdgeEndpoint0082F00AtanUp - q11EdgeEndpoint0082F00AtanDown)) = q11EdgeEndpoint0082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
theorem q11EdgeEndpoint0082F00AtanShifted_exact : atanS q11EdgeEndpoint0082F00AtanReduced = q11EdgeEndpoint0082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeEndpoint0082F00AtanReduced q11EdgeEndpoint0082F00AtanRatio q11EdgeEndpoint0082F00AtanIndex q11EdgeEndpoint0082F00AtanSeries q11EdgeEndpoint0082F00AtanShifted
    q11EdgeEndpoint0082F00AtanIndex_exact q11EdgeEndpoint0082F00AtanRatio_exact q11EdgeEndpoint0082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00AtanSeries.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeEndpoint0082F00AtanSeries.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge10 : ((0 : Rat) + q11EdgeEndpoint0082F00AtanSeries.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : ((0 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge15 : ((0 : Rat) + q11EdgeEndpoint0082F00AtanSeries.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeEndpoint0082F00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge17 : q11EdgeEndpoint0082F00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge21 : ((0 : Rat) + q11EdgeEndpoint0082F00AtanSeries.lo) = q11EdgeEndpoint0082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : ((0 : Rat) + q11EdgeEndpoint0082F00AtanSeries.hi) = q11EdgeEndpoint0082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeEndpoint0082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
theorem q11EdgeEndpoint0082F00AtanPositive_exact : atanP q11EdgeEndpoint0082F00AtanMagnitude = q11EdgeEndpoint0082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeEndpoint0082F00AtanMagnitude q11EdgeEndpoint0082F00AtanReduced q11EdgeEndpoint0082F00AtanShifted q11EdgeEndpoint0082F00AtanPositive
    q11EdgeEndpoint0082F00AtanReduced_exact q11EdgeEndpoint0082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00AtanMagnitude = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge8 : q11EdgeEndpoint0082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F00AtanShifted.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F00AtanShifted.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeEndpoint0082F00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeEndpoint0082F00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge16 : q11EdgeEndpoint0082F00AtanShifted.lo = q11EdgeEndpoint0082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : q11EdgeEndpoint0082F00AtanShifted.hi = q11EdgeEndpoint0082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeEndpoint0082F00AtanValue_exact : atanI q11EdgeEndpoint0082F00AtanArgument = q11EdgeEndpoint0082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeEndpoint0082F00AtanArgument q11EdgeEndpoint0082F00AtanMagnitude q11EdgeEndpoint0082F00AtanPositive q11EdgeEndpoint0082F00AtanValue
    q11EdgeEndpoint0082F00AtanMagnitude_exact q11EdgeEndpoint0082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00AtanArgument = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeEndpoint0082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeEndpoint0082F00AtanPositive.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeEndpoint0082F00AtanPositive.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : 0 < (1 : Nat) := by decide +kernel
  have hInt12 : (0 : Int) * 1 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInt13 : (0 : Int) * 1099511627776 < ((0 : Int)+1) * 1 := by decide +kernel
  have hBridge14 : (rdn q11EdgeEndpoint0082F00AtanPositive.lo) = N3.frac (0) 1099511627776 := root129_rdn_cert (0 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < (1 : Nat) := by decide +kernel
  have hInt16 : ((0 : Int)-1) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInt17 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge18 : (rup q11EdgeEndpoint0082F00AtanPositive.hi) = N3.frac (0) 1099511627776 := root129_rup_cert (0 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeEndpoint0082F00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeEndpoint0082F00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeEndpoint0082F00AtanPositive.lo) = q11EdgeEndpoint0082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeEndpoint0082F00AtanPositive.hi) = q11EdgeEndpoint0082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeEndpoint0082F00 : EV := ⟨⟨((213835597385 : Rat) / 1099511627776), ((53458899347 : Rat) / 274877906944)⟩, ⟨((2346171340733 : Rat) / 2199023255552), ((2346171340735 : Rat) / 2199023255552)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11EdgeEndpoint0082F00AtU_exact : edge q11EdgeEndpoint0082F00U q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F00 := by
  refine q11Edge082_exact q11EdgeEndpoint0082F00U q11EdgeEndpoint0082Y q11EdgeEndpoint0082F00LogArgument q11EdgeEndpoint0082F00AtanArgument q11EdgeEndpoint0082F00LogValue q11EdgeEndpoint0082F00AtanValue q11EdgeEndpoint0082F00
    q11EdgeEndpoint0082F00LogArgument_exact q11EdgeEndpoint0082F00AtanArgument_exact q11EdgeEndpoint0082F00LogValue_exact q11EdgeEndpoint0082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeEndpoint0082F00U = N3.frac (3633) (1250) := by simp only [q11EdgeEndpoint0082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1250 ≤ (3633 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeEndpoint0082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeEndpoint0082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeEndpoint0082F00LogValue.lo = N3.frac (2346171340733) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeEndpoint0082F00LogValue.hi = N3.frac (2346171340735) (1099511627776) := by simp only [q11EdgeEndpoint0082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2346171340733 : Int) * (2199023255552 : Int) = (2346171340733 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) = N3.frac (2346171340733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2346171340735 : Int) * (2199023255552 : Int) = (2346171340735 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) = N3.frac (2346171340735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeEndpoint0082F00AtanValue.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeEndpoint0082F00AtanValue.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2346171340733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147148085181 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) - (1 : Rat)) = N3.frac (147148085181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3633 : Int) * (147148085181 : Int) * (2748779069440000 : Int) = (534588993462573 : Int) * 1250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) - (1 : Rat))) = N3.frac (534588993462573) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge52 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((534588993462573 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (534588993462573 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge57 : ((q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.lo)) = N3.frac (534588993462573) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2346171340735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147148085183 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) - (1 : Rat)) = N3.frac (147148085183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3633 : Int) * (147148085183 : Int) * (2748779069440000 : Int) = (534588993469839 : Int) * 1250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) - (1 : Rat))) = N3.frac (534588993469839) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (0 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge72 : (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2748779069440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((534588993469839 : Int) * 1 + (0 : Int) * 2748779069440000) * (2748779069440000 : Int) = (534588993469839 : Int) * 2748779069440000 * 1 := by decide +kernel
  have hBridge77 : ((q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.hi)) = N3.frac (534588993469839) (2748779069440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt79 : (213835597385 : Int) * 2748779069440000 ≤ (534588993462573 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (534588993462573 : Int) * 1099511627776 < ((213835597385 : Int)+1) * 2748779069440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.lo))) = N3.frac (213835597385) 1099511627776 := root129_rdn_cert (213835597385 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748779069440000 : Nat) := by decide +kernel
  have hInt83 : ((213835597388 : Int)-1) * 2748779069440000 < (534588993469839 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (534588993469839 : Int) * 1099511627776 ≤ (213835597388 : Int) * 2748779069440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.hi))) = N3.frac (213835597388) 1099511627776 := root129_rup_cert (213835597388 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeEndpoint0082F00.g.lo = N3.frac (213835597385) (1099511627776) := by simp only [q11EdgeEndpoint0082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (213835597385 : Int) * 1099511627776 = (213835597385 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.lo))) = q11EdgeEndpoint0082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeEndpoint0082F00.g.hi = N3.frac (53458899347) (274877906944) := by simp only [q11EdgeEndpoint0082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (213835597388 : Int) * 274877906944 = (53458899347 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeEndpoint0082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) - (1 : Rat))) + (q11EdgeEndpoint0082Y * q11EdgeEndpoint0082F00AtanValue.hi))) = q11EdgeEndpoint0082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeEndpoint0082F00.l.lo = N3.frac (2346171340733) (2199023255552) := by simp only [q11EdgeEndpoint0082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2346171340733 : Int) * 2199023255552 = (2346171340733 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.lo) = q11EdgeEndpoint0082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeEndpoint0082F00.l.hi = N3.frac (2346171340735) (2199023255552) := by simp only [q11EdgeEndpoint0082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2346171340735 : Int) * 2199023255552 = (2346171340735 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeEndpoint0082F00LogValue.hi) = q11EdgeEndpoint0082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeEndpoint0082F00.a.lo = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge110 : q11EdgeEndpoint0082F00AtanValue.lo = q11EdgeEndpoint0082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeEndpoint0082F00.a.hi = N3.frac (0) (1) := by simp only [q11EdgeEndpoint0082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge115 : q11EdgeEndpoint0082F00AtanValue.hi = q11EdgeEndpoint0082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeEndpoint0082F00_exact : edge (q11EdgeEndpoint0082X + frequencyEdge 0) q11EdgeEndpoint0082Y = q11EdgeEndpoint0082F00 := by
  rw [q11EdgeEndpoint0082F00U_exact]
  exact q11EdgeEndpoint0082F00AtU_exact

end Li2Lean.P0.Q11Data
end
