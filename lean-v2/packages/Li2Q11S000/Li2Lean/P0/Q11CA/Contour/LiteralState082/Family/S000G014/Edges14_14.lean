/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G014082E0U : Rat := ((12031907105161740560489 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082E0LogArgument : Rat := ((144783005292345315061857222757597295867919121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082E0AtanArgument : Rat := ((12031907105161740560489 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082E0U_exact : q11EdgeS000G014082X = q11EdgeS000G014082E0U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082E0U = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031907105161740560489 : Int) * 5000618474289343805000 = (12031907105161740560489 : Int) * 5000618474289343805000 := rfl
  have hBridge6 : q11EdgeS000G014082X = q11EdgeS000G014082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G014082E0LogArgument_exact : q11EdgeS000G014082E0U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082E0LogArgument := by
  have hBridge1 : q11EdgeS000G014082E0U = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031907105161740560489 : Int) * (12031907105161740560489 : Int) * (25006185125403884629324626977491878025000000 : Int) = (144766788587241575822854722757597295867919121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082E0U * q11EdgeS000G014082E0U) = N3.frac (144766788587241575822854722757597295867919121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0U ^ 2) = (q11EdgeS000G014082E0U * q11EdgeS000G014082E0U) := pow_two q11EdgeS000G014082E0U
  have hBridge8 : (q11EdgeS000G014082E0U ^ 2) = N3.frac (144766788587241575822854722757597295867919121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144766788587241575822854722757597295867919121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (144783005292345315061857222757597295867919121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082E0U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (144783005292345315061857222757597295867919121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082E0LogArgument = N3.frac (144783005292345315061857222757597295867919121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144783005292345315061857222757597295867919121 : Int) * 25006185125403884629324626977491878025000000 = (144783005292345315061857222757597295867919121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082E0U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082E0AtanArgument_exact : q11EdgeS000G014082E0U / q11EdgeS000G014082Y = q11EdgeS000G014082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G014082E0U = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031907105161740560489 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (12031907105161740560489 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082E0U / q11EdgeS000G014082Y) = N3.frac (12031907105161740560489) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082E0AtanArgument = N3.frac (12031907105161740560489) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031907105161740560489 : Int) * 127344827550000000000 = (12031907105161740560489 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082E0U / q11EdgeS000G014082Y) = q11EdgeS000G014082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082E0LogK : Int := 3
def q11EdgeS000G014082E0LogDown : Rat := ((795756115061 : Rat) / 1099511627776)
def q11EdgeS000G014082E0LogUp : Rat := ((397878057531 : Rat) / 549755813888)
def q11EdgeS000G014082E0LogY : Rat := ((-303755512715 : Rat) / 1895267742837)
theorem q11EdgeS000G014082E0LogK_exact : logRed q11EdgeS000G014082E0LogArgument = q11EdgeS000G014082E0LogK := by
  have hBridge1 : q11EdgeS000G014082E0LogArgument = N3.frac (144783005292345315061857222757597295867919121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11624997869015483390854413953898103337712719 : Int) * 144783005292345315061857222757597295867919121 + (67307432923197128569176911506111356006910089 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082E0LogArgument.num = (144783005292345315061857222757597295867919121 : Int) ∧ q11EdgeS000G014082E0LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (-11624997869015483390854413953898103337712719) (67307432923197128569176911506111356006910089) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144783005292345315061857222757597295867919121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144783005292345315061857222757597295867919121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144783005292345315061857222757597295867919121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144783005292345315061857222757597295867919121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (144783005292345315061857222757597295867919121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082E0LogArgument / pow2z (2 : Int)) = N3.frac (144783005292345315061857222757597295867919121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (100024740501615538517298507909967512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100024740501615538517298507909967512099999999 rfl
  have hInt41 : (4 : Int) * 100024740501615538517298507909967512100000000 < (144783005292345315061857222757597295867919121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34250053870573791116377636632921839203757362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G014082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144783005292345315061857222757597295867919121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G014082E0LogDown_exact : rdn (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK) = q11EdgeS000G014082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogArgument = N3.frac (144783005292345315061857222757597295867919121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200049481003231077034597015819935024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144783005292345315061857222757597295867919121 : Int) * 1 * (200049481003231077034597015819935024200000000 : Int) = (144783005292345315061857222757597295867919121 : Int) * 25006185125403884629324626977491878025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK) = N3.frac (144783005292345315061857222757597295867919121) (200049481003231077034597015819935024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200049481003231077034597015819935024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795756115061 : Int) * 200049481003231077034597015819935024200000000 ≤ (144783005292345315061857222757597295867919121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187337466836467525332981875592611952425104896 rfl
  have hInt18 : (144783005292345315061857222757597295867919121 : Int) * 1099511627776 < ((795756115061 : Int)+1) * 200049481003231077034597015819935024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12712014166763551701615140227323071774895103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK)) = N3.frac (795756115061) 1099511627776 := root129_rdn_cert (795756115061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082E0LogDown = N3.frac (795756115061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795756115061 : Int) * 1099511627776 = (795756115061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK)) = q11EdgeS000G014082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082E0LogUp_exact : rup (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK) = q11EdgeS000G014082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogArgument = N3.frac (144783005292345315061857222757597295867919121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200049481003231077034597015819935024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144783005292345315061857222757597295867919121 : Int) * 1 * (200049481003231077034597015819935024200000000 : Int) = (144783005292345315061857222757597295867919121 : Int) * 25006185125403884629324626977491878025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK) = N3.frac (144783005292345315061857222757597295867919121) (200049481003231077034597015819935024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200049481003231077034597015819935024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795756115062 : Int)-1) * 200049481003231077034597015819935024200000000 < (144783005292345315061857222757597295867919121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187337466836467525332981875592611952425104895 rfl
  have hInt18 : (144783005292345315061857222757597295867919121 : Int) * 1099511627776 ≤ (795756115062 : Int) * 200049481003231077034597015819935024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12712014166763551701615140227323071774895104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK)) = N3.frac (795756115062) 1099511627776 := root129_rup_cert (795756115062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082E0LogUp = N3.frac (397878057531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795756115062 : Int) * 549755813888 = (397878057531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082E0LogArgument / pow2z q11EdgeS000G014082E0LogK)) = q11EdgeS000G014082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082E0LogY_exact : logCoordinate q11EdgeS000G014082E0LogDown = q11EdgeS000G014082E0LogY := by
  have hBridge1 : q11EdgeS000G014082E0LogDown = N3.frac (795756115061) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795756115061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303755512715 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082E0LogDown - (1 : Rat)) = N3.frac (-303755512715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795756115061 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895267742837 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082E0LogDown + (1 : Rat)) = N3.frac (1895267742837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303755512715 : Int) * 1099511627776 * (1895267742837 : Int) = (-303755512715 : Int) * 1099511627776 * (1895267742837 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082E0LogDown - (1 : Rat)) / (q11EdgeS000G014082E0LogDown + (1 : Rat))) = N3.frac (-303755512715) (1895267742837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082E0LogDown = ((q11EdgeS000G014082E0LogDown - (1 : Rat)) / (q11EdgeS000G014082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082E0LogDown = N3.frac (-303755512715) (1895267742837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt23 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303755512715 : Int) * 1895267742837 = (-303755512715 : Int) * 1895267742837 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082E0LogDown = q11EdgeS000G014082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082E0LogH0 : Rat := ((2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388 : Rat) / 2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113)
def q11EdgeS000G014082E0LogH1 : Rat := ((206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219 : Rat) / 610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777)
def q11EdgeS000G014082E0LogH2 : Rat := ((173121290465448914027254819106053048444008739102539374813926406533128445408 : Rat) / 849698518511335559639946845539845348597318930300140531997210036220749540165)
def q11EdgeS000G014082E0LogH3 : Rat := ((6896447426658163803817082904382444498777729931051 : Rat) / 47310083506362123149458240409258721167275791368457)
def q11EdgeS000G014082E0LogH4 : Rat := ((1494179432998733227886492 : Rat) / 13170812662474341470964753)
def q11EdgeS000G014082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082E0LogP1 : Rat := ((92267411504752526671225 : Rat) / 3592039817038456764808569)
def q11EdgeS000G014082E0LogP2 : Rat := ((8513275225787338918099871077935704979243000625 : Rat) / 12902750047189669949852247384343287591075215827761)
def q11EdgeS000G014082E0LogP3 : Rat := ((785497868510935379016318964953030335058536325691207582980711844515625 : Rat) / 46347191918800121434906191574900655378035578016371301745302365612040884009)
def q11EdgeS000G014082E0LogP4 : Rat := ((72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625 : Rat) / 166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121)
def q11EdgeS000G014082E0LogP5 : Rat := ((6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625 : Rat) / 598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849)
def q11EdgeS000G014082E0LogP6 : Rat := ((617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625 : Rat) / 2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081)
theorem q11EdgeS000G014082E0LogH6_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 6 0 = q11EdgeS000G014082E0LogH6 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082E0LogH5_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 5 1 = q11EdgeS000G014082E0LogH5 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92267411504752526671225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592039817038456764808569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH6)) = q11EdgeS000G014082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 5 0 q11EdgeS000G014082E0LogH6 q11EdgeS000G014082E0LogH5 q11EdgeS000G014082E0LogH6_exact hBridge32
theorem q11EdgeS000G014082E0LogH4_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 4 2 = q11EdgeS000G014082E0LogH4 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH4 = N3.frac (1494179432998733227886492) (13170812662474341470964753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39512437987423024412894259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92267411504752526671225 : Int) * (1 : Int) * (39512437987423024412894259 : Int) = (92267411504752526671225 : Int) * 3592039817038456764808569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH5) = N3.frac (92267411504752526671225) (39512437987423024412894259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39512437987423024412894259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13170812662474341470964753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39512437987423024412894259 + (92267411504752526671225 : Int) * 9) * (13170812662474341470964753 : Int) = (1494179432998733227886492 : Int) * 9 * 39512437987423024412894259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH5)) = N3.frac (1494179432998733227886492) (13170812662474341470964753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13170812662474341470964753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13170812662474341470964753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494179432998733227886492 : Int) * 13170812662474341470964753 = (1494179432998733227886492 : Int) * 13170812662474341470964753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH5)) = q11EdgeS000G014082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 4 1 q11EdgeS000G014082E0LogH5 q11EdgeS000G014082E0LogH4 q11EdgeS000G014082E0LogH5_exact hBridge32
theorem q11EdgeS000G014082E0LogH3_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 3 3 = q11EdgeS000G014082E0LogH3 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH3 = N3.frac (6896447426658163803817082904382444498777729931051) (47310083506362123149458240409258721167275791368457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E0LogH4 = N3.frac (1494179432998733227886492) (13170812662474341470964753) := rfl
  have hInt19 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13170812662474341470964753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47310083506362123149458240409258721167275791368457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92267411504752526671225 : Int) * (1494179432998733227886492 : Int) * (47310083506362123149458240409258721167275791368457 : Int) = (137864068606431925323048560202627189166902592700 : Int) * 3592039817038456764808569 * 13170812662474341470964753 := rfl
  have hBridge23 : ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH4) = N3.frac (137864068606431925323048560202627189166902592700) (47310083506362123149458240409258721167275791368457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47310083506362123149458240409258721167275791368457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47310083506362123149458240409258721167275791368457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47310083506362123149458240409258721167275791368457 + (137864068606431925323048560202627189166902592700 : Int) * 7) * (47310083506362123149458240409258721167275791368457 : Int) = (6896447426658163803817082904382444498777729931051 : Int) * 7 * 47310083506362123149458240409258721167275791368457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH4)) = N3.frac (6896447426658163803817082904382444498777729931051) (47310083506362123149458240409258721167275791368457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47310083506362123149458240409258721167275791368457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47310083506362123149458240409258721167275791368457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6896447426658163803817082904382444498777729931051 : Int) * 47310083506362123149458240409258721167275791368457 = (6896447426658163803817082904382444498777729931051 : Int) * 47310083506362123149458240409258721167275791368457 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH4)) = q11EdgeS000G014082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 3 2 q11EdgeS000G014082E0LogH4 q11EdgeS000G014082E0LogH3 q11EdgeS000G014082E0LogH4_exact hBridge32
theorem q11EdgeS000G014082E0LogH2_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 2 4 = q11EdgeS000G014082E0LogH2 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH2 = N3.frac (173121290465448914027254819106053048444008739102539374813926406533128445408) (849698518511335559639946845539845348597318930300140531997210036220749540165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E0LogH3 = N3.frac (6896447426658163803817082904382444498777729931051) (47310083506362123149458240409258721167275791368457) := rfl
  have hInt19 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47310083506362123149458240409258721167275791368457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169939703702267111927989369107969069719463786060028106399442007244149908033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92267411504752526671225 : Int) * (6896447426658163803817082904382444498777729931051 : Int) * (169939703702267111927989369107969069719463786060028106399442007244149908033 : Int) = (636317352636360419853089999616795744908990608502253682896879857795707475 : Int) * 3592039817038456764808569 * 47310083506362123149458240409258721167275791368457 := rfl
  have hBridge23 : ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH3) = N3.frac (636317352636360419853089999616795744908990608502253682896879857795707475) (169939703702267111927989369107969069719463786060028106399442007244149908033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169939703702267111927989369107969069719463786060028106399442007244149908033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (849698518511335559639946845539845348597318930300140531997210036220749540165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169939703702267111927989369107969069719463786060028106399442007244149908033 + (636317352636360419853089999616795744908990608502253682896879857795707475 : Int) * 5) * (849698518511335559639946845539845348597318930300140531997210036220749540165 : Int) = (173121290465448914027254819106053048444008739102539374813926406533128445408 : Int) * 5 * 169939703702267111927989369107969069719463786060028106399442007244149908033 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH3)) = N3.frac (173121290465448914027254819106053048444008739102539374813926406533128445408) (849698518511335559639946845539845348597318930300140531997210036220749540165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (849698518511335559639946845539845348597318930300140531997210036220749540165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (849698518511335559639946845539845348597318930300140531997210036220749540165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173121290465448914027254819106053048444008739102539374813926406533128445408 : Int) * 849698518511335559639946845539845348597318930300140531997210036220749540165 = (173121290465448914027254819106053048444008739102539374813926406533128445408 : Int) * 849698518511335559639946845539845348597318930300140531997210036220749540165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH3)) = q11EdgeS000G014082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 2 3 q11EdgeS000G014082E0LogH3 q11EdgeS000G014082E0LogH2 q11EdgeS000G014082E0LogH3_exact hBridge32
theorem q11EdgeS000G014082E0LogH1_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 1 5 = q11EdgeS000G014082E0LogH1 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH1 = N3.frac (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219) (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E0LogH2 = N3.frac (173121290465448914027254819106053048444008739102539374813926406533128445408) (849698518511335559639946845539845348597318930300140531997210036220749540165) := rfl
  have hInt19 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (849698518511335559639946845539845348597318930300140531997210036220749540165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92267411504752526671225 : Int) * (173121290465448914027254819106053048444008739102539374813926406533128445408 : Int) * (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) = (3194690669521873006614955773614699863196743772988001941910216926247474584685647283068048275396960 : Int) * 3592039817038456764808569 * 849698518511335559639946845539845348597318930300140531997210036220749540165 := rfl
  have hBridge23 : ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH2) = N3.frac (3194690669521873006614955773614699863196743772988001941910216926247474584685647283068048275396960) (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 + (3194690669521873006614955773614699863196743772988001941910216926247474584685647283068048275396960 : Int) * 3) * (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) = (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219 : Int) * 3 * 610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH2)) = N3.frac (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219) (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219 : Int) * 610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 = (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219 : Int) * 610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH2)) = q11EdgeS000G014082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 1 4 q11EdgeS000G014082E0LogH2 q11EdgeS000G014082E0LogH1 q11EdgeS000G014082E0LogH2_exact hBridge32
theorem q11EdgeS000G014082E0LogH0_exact : hsum (q11EdgeS000G014082E0LogY ^ 2) 0 6 = q11EdgeS000G014082E0LogH0 := by
  have hBridge1 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt2 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge6 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge8 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E0LogH0 = N3.frac (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388) (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E0LogH1 = N3.frac (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219) (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777) := rfl
  have hInt19 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92267411504752526671225 : Int) * (206671418067608909817231435593531152871049887986638974637564317378024143564348693186481992342175219 : Int) * (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) = (19069036777114817529719086352812923757769319043989712100646260672644865457297258106705935826190059837809982434729755373275 : Int) * 3592039817038456764808569 * 610430182194261110431849439459749359023559432640952918086962301355330006938989137710241832200334777 := rfl
  have hBridge23 : ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH1) = N3.frac (19069036777114817529719086352812923757769319043989712100646260672644865457297258106705935826190059837809982434729755373275) (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 + (19069036777114817529719086352812923757769319043989712100646260672644865457297258106705935826190059837809982434729755373275 : Int) * 1) * (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) = (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388 : Int) * 1 * 2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH1)) = N3.frac (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388) (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388 : Int) * 2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 = (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388 : Int) * 2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082E0LogY ^ 2) * q11EdgeS000G014082E0LogH1)) = q11EdgeS000G014082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 0 5 q11EdgeS000G014082E0LogH1 q11EdgeS000G014082E0LogH0 q11EdgeS000G014082E0LogH1_exact hBridge32
theorem q11EdgeS000G014082E0LogP0_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082E0LogP0 := by
  have hBridge1 : q11EdgeS000G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082E0LogP1_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082E0LogP1 := by
  have hBridge1 : q11EdgeS000G014082E0LogP1 = N3.frac (92267411504752526671225) (3592039817038456764808569) := rfl
  have hBridge2 : q11EdgeS000G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt4 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge8 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge10 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92267411504752526671225 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1 * 3592039817038456764808569 := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogP0 * (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92267411504752526671225 : Int) * 3592039817038456764808569 = (92267411504752526671225 : Int) * 3592039817038456764808569 := rfl
  have hBridge19 : (q11EdgeS000G014082E0LogP0 * (q11EdgeS000G014082E0LogY ^ 2)) = q11EdgeS000G014082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 0 q11EdgeS000G014082E0LogP0 q11EdgeS000G014082E0LogP1 q11EdgeS000G014082E0LogP0_exact hBridge19
theorem q11EdgeS000G014082E0LogP2_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082E0LogP2 := by
  have hBridge1 : q11EdgeS000G014082E0LogP2 = N3.frac (8513275225787338918099871077935704979243000625) (12902750047189669949852247384343287591075215827761) := rfl
  have hBridge2 : q11EdgeS000G014082E0LogP1 = N3.frac (92267411504752526671225) (3592039817038456764808569) := rfl
  have hBridge3 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt4 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge8 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge10 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge9.trans hBridge8
  have hInt11 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12902750047189669949852247384343287591075215827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92267411504752526671225 : Int) * (92267411504752526671225 : Int) * (12902750047189669949852247384343287591075215827761 : Int) = (8513275225787338918099871077935704979243000625 : Int) * 3592039817038456764808569 * 3592039817038456764808569 := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogP1 * (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (8513275225787338918099871077935704979243000625) (12902750047189669949852247384343287591075215827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12902750047189669949852247384343287591075215827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12902750047189669949852247384343287591075215827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8513275225787338918099871077935704979243000625 : Int) * 12902750047189669949852247384343287591075215827761 = (8513275225787338918099871077935704979243000625 : Int) * 12902750047189669949852247384343287591075215827761 := rfl
  have hBridge19 : (q11EdgeS000G014082E0LogP1 * (q11EdgeS000G014082E0LogY ^ 2)) = q11EdgeS000G014082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 1 q11EdgeS000G014082E0LogP1 q11EdgeS000G014082E0LogP2 q11EdgeS000G014082E0LogP1_exact hBridge19
theorem q11EdgeS000G014082E0LogP3_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082E0LogP3 := by
  have hBridge1 : q11EdgeS000G014082E0LogP3 = N3.frac (785497868510935379016318964953030335058536325691207582980711844515625) (46347191918800121434906191574900655378035578016371301745302365612040884009) := rfl
  have hBridge2 : q11EdgeS000G014082E0LogP2 = N3.frac (8513275225787338918099871077935704979243000625) (12902750047189669949852247384343287591075215827761) := rfl
  have hBridge3 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt4 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge8 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge10 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge9.trans hBridge8
  have hInt11 : (12902750047189669949852247384343287591075215827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46347191918800121434906191574900655378035578016371301745302365612040884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8513275225787338918099871077935704979243000625 : Int) * (92267411504752526671225 : Int) * (46347191918800121434906191574900655378035578016371301745302365612040884009 : Int) = (785497868510935379016318964953030335058536325691207582980711844515625 : Int) * 12902750047189669949852247384343287591075215827761 * 3592039817038456764808569 := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogP2 * (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (785497868510935379016318964953030335058536325691207582980711844515625) (46347191918800121434906191574900655378035578016371301745302365612040884009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46347191918800121434906191574900655378035578016371301745302365612040884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46347191918800121434906191574900655378035578016371301745302365612040884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (785497868510935379016318964953030335058536325691207582980711844515625 : Int) * 46347191918800121434906191574900655378035578016371301745302365612040884009 = (785497868510935379016318964953030335058536325691207582980711844515625 : Int) * 46347191918800121434906191574900655378035578016371301745302365612040884009 := rfl
  have hBridge19 : (q11EdgeS000G014082E0LogP2 * (q11EdgeS000G014082E0LogY ^ 2)) = q11EdgeS000G014082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 2 q11EdgeS000G014082E0LogP2 q11EdgeS000G014082E0LogP3 q11EdgeS000G014082E0LogP2_exact hBridge19
theorem q11EdgeS000G014082E0LogP4_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082E0LogP4 := by
  have hBridge1 : q11EdgeS000G014082E0LogP4 = N3.frac (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625) (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121) := rfl
  have hBridge2 : q11EdgeS000G014082E0LogP3 = N3.frac (785497868510935379016318964953030335058536325691207582980711844515625) (46347191918800121434906191574900655378035578016371301745302365612040884009) := rfl
  have hBridge3 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt4 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge8 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge10 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge9.trans hBridge8
  have hInt11 : (46347191918800121434906191574900655378035578016371301745302365612040884009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785497868510935379016318964953030335058536325691207582980711844515625 : Int) * (92267411504752526671225 : Int) * (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 : Int) = (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625 : Int) * 46347191918800121434906191574900655378035578016371301745302365612040884009 * 3592039817038456764808569 := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogP3 * (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625) (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625 : Int) * 166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 = (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625 : Int) * 166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 := rfl
  have hBridge19 : (q11EdgeS000G014082E0LogP3 * (q11EdgeS000G014082E0LogY ^ 2)) = q11EdgeS000G014082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 3 q11EdgeS000G014082E0LogP3 q11EdgeS000G014082E0LogP4 q11EdgeS000G014082E0LogP3_exact hBridge19
theorem q11EdgeS000G014082E0LogP5_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082E0LogP5 := by
  have hBridge1 : q11EdgeS000G014082E0LogP5 = N3.frac (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625) (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849) := rfl
  have hBridge2 : q11EdgeS000G014082E0LogP4 = N3.frac (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625) (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121) := rfl
  have hBridge3 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt4 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge8 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge10 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge9.trans hBridge8
  have hInt11 : (166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72475855070004466435895775618922838182289910447000864050259713542440990480484273053750390625 : Int) * (92267411504752526671225 : Int) * (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 : Int) = (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625 : Int) * 166480958780253030117777119852658916097334390720259886750989718551453638256087946648247772418273121 * 3592039817038456764808569 := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogP4 * (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625) (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625 : Int) * 598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 = (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625 : Int) * 598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 := rfl
  have hBridge19 : (q11EdgeS000G014082E0LogP4 * (q11EdgeS000G014082E0LogY ^ 2)) = q11EdgeS000G014082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 4 q11EdgeS000G014082E0LogP4 q11EdgeS000G014082E0LogP5 q11EdgeS000G014082E0LogP4_exact hBridge19
theorem q11EdgeS000G014082E0LogP6_exact : (q11EdgeS000G014082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082E0LogP6 := by
  have hBridge1 : q11EdgeS000G014082E0LogP6 = N3.frac (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625) (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081) := rfl
  have hBridge2 : q11EdgeS000G014082E0LogP5 = N3.frac (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625) (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849) := rfl
  have hBridge3 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hInt4 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge8 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge10 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge9.trans hBridge8
  have hInt11 : (598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6687159543902906845718767766359290687666494049778185262025458039502005150629004274377956745624721496959074697265625 : Int) * (92267411504752526671225 : Int) * (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 : Int) = (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625 : Int) * 598006232717406956594872875041846659153761725761604378620384228648184386588503027177063754366574459543701148798311123173849 * 3592039817038456764808569 := rfl
  have hBridge15 : (q11EdgeS000G014082E0LogP5 * (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625) (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625 : Int) * 2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 = (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625 : Int) * 2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 := rfl
  have hBridge19 : (q11EdgeS000G014082E0LogP5 * (q11EdgeS000G014082E0LogY ^ 2)) = q11EdgeS000G014082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0LogY ^ 2) 5 q11EdgeS000G014082E0LogP5 q11EdgeS000G014082E0LogP6 q11EdgeS000G014082E0LogP5_exact hBridge19
def q11EdgeS000G014082E0LogPositive : QI := ⟨((1930866560851 : Rat) / 1099511627776), ((1930866561061 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082E0LogPositive_exact : logPos q11EdgeS000G014082E0LogArgument q11EdgeS000G014082E0LogK = q11EdgeS000G014082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082E0LogArgument q11EdgeS000G014082E0LogK q11EdgeS000G014082E0LogDown q11EdgeS000G014082E0LogUp q11EdgeS000G014082E0LogY q11EdgeS000G014082E0LogH0 q11EdgeS000G014082E0LogP6 q11EdgeS000G014082E0LogPositive
    q11EdgeS000G014082E0LogDown_exact q11EdgeS000G014082E0LogUp_exact q11EdgeS000G014082E0LogY_exact q11EdgeS000G014082E0LogH0_exact q11EdgeS000G014082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0LogDown = N3.frac (795756115061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082E0LogUp = N3.frac (397878057531) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G014082E0LogY = N3.frac (-303755512715) (1895267742837) := rfl
  have hBridge7 : q11EdgeS000G014082E0LogH0 = N3.frac (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388) (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113) := rfl
  have hBridge8 : q11EdgeS000G014082E0LogP6 = N3.frac (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625) (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795756115061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795756115060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895267742837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895267742836 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303755512715 : Int) * 1 < (0 : Int) * 1895267742837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303755512714 rfl
  have hBridge16 : q11EdgeS000G014082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082E0LogY) = N3.frac (303755512715) (1895267742837) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303755512715) (1895267742837))
  have hInt18 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303755512715 : Int) * (2211758556740940325044252961506250673988228980169872433708721765715987616281808357755939701836963078164714194695203873677388 : Int) * (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) = (-671833854404632747865035813386488332154608807746321168897337628912339927456271379637527610968110947146447381431079985800329084441988420 : Int) * 1895267742837 * 2192689519963825507514533875153437750230459661125882721608075505043342750824511099649233766010773018326904212260474118304113 := rfl
  have hBridge22 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0) = N3.frac (-671833854404632747865035813386488332154608807746321168897337628912339927456271379637527610968110947146447381431079985800329084441988420) (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-671833854404632747865035813386488332154608807746321168897337628912339927456271379637527610968110947146447381431079985800329084441988420 : Int) * (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) = (-1343667708809265495730071626772976664309217615492642337794675257824679854912542759275055221936221894292894762862159971600658168883976840 : Int) * 1 * 4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) = N3.frac (-1343667708809265495730071626772976664309217615492642337794675257824679854912542759275055221936221894292894762862159971600658168883976840) (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4071152994913730928867712516296773911531159410888354101718493405581283798257776155051351157331317300291912952083765137112715117616489726368824117882146021513797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303755512715 : Int) * (617006901435222726067235929887693610742206729562393087423896848659669968805886200314521507976802770262619835490855956910739425390869140625 : Int) * (4071152994913730928867712516296773911531159410888354101718493405581283798257776155051351157331317300291912952083765137112715117616489726368824117882146021513797 : Int) = (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * 1895267742837 * 2148062198758091282127245804807387036141185197061293143551108381830415854070774389402398742141156303772390764315701663739113449790806268518191912081 := rfl
  have hBridge32 : ((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) = N3.frac (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875) (4071152994913730928867712516296773911531159410888354101718493405581283798257776155051351157331317300291912952083765137112715117616489726368824117882146021513797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895267742837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303755512715 : Int) * (-303755512715 : Int) * (3592039817038456764808569 : Int) = (92267411504752526671225 : Int) * 1895267742837 * 1895267742837 := rfl
  have hBridge37 : (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) = N3.frac (92267411504752526671225) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082E0LogY ^ 2) = (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogY) := pow_two q11EdgeS000G014082E0LogY
  have hBridge39 : (q11EdgeS000G014082E0LogY ^ 2) = N3.frac (92267411504752526671225) (3592039817038456764808569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592039817038456764808569 - (92267411504752526671225 : Int) * 1) * (3592039817038456764808569 : Int) = (3499772405533704238137344 : Int) * 1 * 3592039817038456764808569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2)) = N3.frac (3499772405533704238137344) (3592039817038456764808569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4071152994913730928867712516296773911531159410888354101718493405581283798257776155051351157331317300291912952083765137112715117616489726368824117882146021513797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592039817038456764808569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3966578778642873456976578769584687570462106151808863245802083894348634850911578657055160653509702859455662423683533179681103591729112328660347975204313992527872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3499772405533704238137344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * 3592039817038456764808569 * (3966578778642873456976578769584687570462106151808863245802083894348634850911578657055160653509702859455662423683533179681103591729112328660347975204313992527872 : Int) = (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * 4071152994913730928867712516296773911531159410888354101718493405581283798257776155051351157331317300291912952083765137112715117616489726368824117882146021513797 * (3499772405533704238137344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))) = N3.frac (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875) (3966578778642873456976578769584687570462106151808863245802083894348634850911578657055160653509702859455662423683533179681103591729112328660347975204313992527872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3966578778642873456976578769584687570462106151808863245802083894348634850911578657055160653509702859455662423683533179681103591729112328660347975204313992527872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * (1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 : Int) = (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * 1 * 3966578778642873456976578769584687570462106151808863245802083894348634850911578657055160653509702859455662423683533179681103591729112328660347975204313992527872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2)))) = N3.frac (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875) (1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G014082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G014082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397878057531 : Int) * 1099511627776 - (795756115061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G014082E0LogUp - q11EdgeS000G014082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795756115061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795756115061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795756115061 : Int) = (1 : Int) * 1099511627776 * (795756115061 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082E0LogUp - q11EdgeS000G014082E0LogDown) / q11EdgeS000G014082E0LogDown) = N3.frac (1) (795756115061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1343667708809265495730071626772976664309217615492642337794675257824679854912542759275055221936221894292894762862159971600658168883976840 : Int) * 1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 - (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * 4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581) * (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) = (-7053796756307657636307469485570304931339254413546350942892312479809806832425549454286697345788226086015823746475279919686498350170584416273026144013774668685065 : Int) * 4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 * 1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) = N3.frac (-7053796756307657636307469485570304931339254413546350942892312479809806832425549454286697345788226086015823746475279919686498350170584416273026144013774668685065) (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7053796756307657636307469485570304931339254413546350942892312479809806832425549454286697345788226086015823746475279919686498350170584416273026144013774668685065 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296) * (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 : Int) = (18268433114194134837011225175587831125677709812638886653114326009569358480888618540338606782293322941910872312249673468381808790987329547968151099616059864286594745594659597923 : Int) * 21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogK : Rat) * L2.lo)) = N3.frac (18268433114194134837011225175587831125677709812638886653114326009569358480888618540338606782293322941910872312249673468381808790987329547968151099616059864286594745594659597923) (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1343667708809265495730071626772976664309217615492642337794675257824679854912542759275055221936221894292894762862159971600658168883976840 : Int) * 1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 + (187419247694149548516773245445906165099828636828748059852817605807890811917320019086480674915388687807554443328653904885633601649367945090018310546875 : Int) * 4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581) * (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) = (-7053796752184434187036179418201293531529318781350120932659855163047819504651951592105656925885651237877272614709082166456112442686645179986931352033371836653815 : Int) * 4155733717244184619518796599534230721920270658507031659901315709394965025208517672526256062143802788269973380560816323709693951843388581 * 1983289389321436728488289384792343785231053075904431622901041947174317425455789328527580326754851429727831211841766589840551795864556164330173987602156996263936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) = N3.frac (-7053796752184434187036179418201293531529318781350120932659855163047819504651951592105656925885651237877272614709082166456112442686645179986931352033371836653815) (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795756115061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7053796752184434187036179418201293531529318781350120932659855163047819504651951592105656925885651237877272614709082166456112442686645179986931352033371836653815 : Int) * 795756115061 + (1 : Int) * 21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296) * (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) = (-7053796752157018521771874853690031679903423567603177906282501816233899127472985963079863289046014797575352292213553490992484766655572793547758714026257831698679 : Int) * 21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 * 795756115061 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogUp - q11EdgeS000G014082E0LogDown) / q11EdgeS000G014082E0LogDown)) = N3.frac (-7053796752157018521771874853690031679903423567603177906282501816233899127472985963079863289046014797575352292213553490992484766655572793547758714026257831698679) (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7053796752157018521771874853690031679903423567603177906282501816233899127472985963079863289046014797575352292213553490992484766655572793547758714026257831698679 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296) * (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 : Int) = (18268433116173313797144321480351568166901209299391072656571603028631760227880871784482849322548989835050655029498893613547744313784813907799963786179097350558110468628026364317 : Int) * 21816183282535804013371183232715781637541583834948747851911461418917491680013682613803383594303365727006143330259432488246069754510117807631913863623726958903296 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogUp - q11EdgeS000G014082E0LogDown) / q11EdgeS000G014082E0LogDown)) + ((q11EdgeS000G014082E0LogK : Rat) * L2.hi)) = N3.frac (18268433116173313797144321480351568166901209299391072656571603028631760227880871784482849322548989835050655029498893613547744313784813907799963786179097350558110468628026364317) (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930866560851 : Int) * 10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 ≤ (18268433114194134837011225175587831125677709812638886653114326009569358480888618540338606782293322941910872312249673468381808790987329547968151099616059864286594745594659597923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3581145370159247938787824400706341300855032982827467060964601067410316302954963692101086610959301144873178286686367861047169547476901231207130117499646856832779604939398709248 rfl
  have hInt115 : (18268433114194134837011225175587831125677709812638886653114326009569358480888618540338606782293322941910872312249673468381808790987329547968151099616059864286594745594659597923 : Int) * 1099511627776 < ((1930866560851 : Int)+1) * 10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6821621469123648109458169801295126231084275104973869156873429470632463466949021624081709673860953050819906110753318193299901983108443945314130079006723191167220395060601290751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogK : Rat) * L2.lo))) = N3.frac (1930866560851) 1099511627776 := root129_rdn_cert (1930866560851 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930866561061 : Int)-1) * 10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 < (18268433116173313797144321480351568166901209299391072656571603028631760227880871784482849322548989835050655029498893613547744313784813907799963786179097350558110468628026364317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5533156075985701517122133474875562427536222819982816434674544771987820924074888184950175968081317190660934099760766799432805331717435929916778412969812560027449284427872468991 rfl
  have hInt119 : (18268433116173313797144321480351568166901209299391072656571603028631760227880871784482849322548989835050655029498893613547744313784813907799963786179097350558110468628026364317 : Int) * 1099511627776 ≤ (1930866561061 : Int) * 10402766839282896048245994202001467531939308087801336217838030538042779769903985316182796284820254195693084397439686054347071530585345176521260196506370048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4869610763297194531123860727125905104403085267818519783163485766054958845829097131232620316738937005032150297678919254914266198867909246604481783536557487972550715572127531008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogUp - q11EdgeS000G014082E0LogDown) / q11EdgeS000G014082E0LogDown)) + ((q11EdgeS000G014082E0LogK : Rat) * L2.hi))) = N3.frac (1930866561061) 1099511627776 := root129_rup_cert (1930866561061 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082E0LogPositive.lo = N3.frac (1930866560851) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G014082E0LogPositive.hi = N3.frac (1930866561061) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930866560851 : Int) * 1099511627776 = (1930866560851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogK : Rat) * L2.lo))) = q11EdgeS000G014082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930866561061 : Int) * 1099511627776 = (1930866561061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082E0LogY * q11EdgeS000G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082E0LogY) * q11EdgeS000G014082E0LogP6) / ((1 : Rat) - (q11EdgeS000G014082E0LogY ^ 2))))) + ((q11EdgeS000G014082E0LogUp - q11EdgeS000G014082E0LogDown) / q11EdgeS000G014082E0LogDown)) + ((q11EdgeS000G014082E0LogK : Rat) * L2.hi))) = q11EdgeS000G014082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082E0LogValue : QI := ⟨((1930866560851 : Rat) / 1099511627776), ((1930866561061 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082E0LogValue_exact : logI q11EdgeS000G014082E0LogArgument = q11EdgeS000G014082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082E0LogArgument q11EdgeS000G014082E0LogK q11EdgeS000G014082E0LogPositive q11EdgeS000G014082E0LogValue q11EdgeS000G014082E0LogK_exact q11EdgeS000G014082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0LogArgument = N3.frac (144783005292345315061857222757597295867919121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (144783005292345315061857222757597295867919121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144783005292345315061857222757597295867919120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082E0LogPositive.lo = N3.frac (1930866560851) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082E0LogPositive.hi = N3.frac (1930866561061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082E0LogValue.lo = N3.frac (1930866560851) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082E0LogValue.hi = N3.frac (1930866561061) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930866560851 : Int) * 1099511627776 = (1930866560851 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082E0LogPositive.lo = q11EdgeS000G014082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930866561061 : Int) * 1099511627776 = (1930866561061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082E0LogPositive.hi = q11EdgeS000G014082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082E0AtanMagnitude : Rat := ((12031907105161740560489 : Rat) / 127344827550000000000)
def q11EdgeS000G014082E0AtanReduced : Rat := ((127344827550000000000 : Rat) / 12031907105161740560489)
def q11EdgeS000G014082E0AtanRatio : Rat := ((127344827550000000000 : Rat) / 12031907105161740560489)
def q11EdgeS000G014082E0AtanDown : Rat := ((5818575451 : Rat) / 549755813888)
def q11EdgeS000G014082E0AtanUp : Rat := ((11637150903 : Rat) / 1099511627776)
def q11EdgeS000G014082E0AtanIndex : Nat := 0
theorem q11EdgeS000G014082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082E0AtanArgument = q11EdgeS000G014082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082E0AtanArgument = N3.frac (12031907105161740560489) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (12031907105161740560489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031907105161740560489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082E0AtanMagnitude = N3.frac (12031907105161740560489) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031907105161740560489 : Int) * 127344827550000000000 = (12031907105161740560489 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082E0AtanArgument = q11EdgeS000G014082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082E0AtanMagnitude = q11EdgeS000G014082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G014082E0AtanMagnitude = N3.frac (12031907105161740560489) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (12031907105161740560489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11904562277611740560488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (12031907105161740560489 : Int) = (127344827550000000000 : Int) * 1 * (12031907105161740560489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082E0AtanMagnitude) = N3.frac (127344827550000000000) (12031907105161740560489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082E0AtanReduced = N3.frac (127344827550000000000) (12031907105161740560489) := rfl
  have hInt14 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 12031907105161740560489 = (127344827550000000000 : Int) * 12031907105161740560489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082E0AtanMagnitude) = q11EdgeS000G014082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082E0AtanIndex_exact : atIdx q11EdgeS000G014082E0AtanReduced = q11EdgeS000G014082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G014082E0AtanReduced = N3.frac (127344827550000000000) (12031907105161740560489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031907105161740560489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031907105161740560488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 12031907105161740560489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11013148484761740560488 rfl
  have hBridge13 : q11EdgeS000G014082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082E0AtanIndex]
theorem q11EdgeS000G014082E0AtanRatio_exact : (q11EdgeS000G014082E0AtanReduced - (q11EdgeS000G014082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082E0AtanReduced * ((q11EdgeS000G014082E0AtanIndex : Rat) / 4)) = q11EdgeS000G014082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G014082E0AtanReduced = N3.frac (127344827550000000000) (12031907105161740560489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 12031907105161740560489) * (12031907105161740560489 : Int) = (127344827550000000000 : Int) * 12031907105161740560489 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082E0AtanReduced - ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (12031907105161740560489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031907105161740560489 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082E0AtanReduced * ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082E0AtanReduced * ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (12031907105161740560489 : Int) = (127344827550000000000 : Int) * 12031907105161740560489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082E0AtanReduced - ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082E0AtanReduced * ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (12031907105161740560489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082E0AtanRatio = N3.frac (127344827550000000000) (12031907105161740560489) := rfl
  have hInt35 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031907105161740560489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 12031907105161740560489 = (127344827550000000000 : Int) * 12031907105161740560489 := rfl
  have hBridge38 : ((q11EdgeS000G014082E0AtanReduced - ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082E0AtanReduced * ((q11EdgeS000G014082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082E0AtanDown_exact : rdn q11EdgeS000G014082E0AtanRatio = q11EdgeS000G014082E0AtanDown := by
  have hBridge1 : q11EdgeS000G014082E0AtanRatio = N3.frac (127344827550000000000) (12031907105161740560489) := rfl
  have hInt2 : 0 < (12031907105161740560489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11637150902 : Int) * 12031907105161740560489 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6741352009415448088922 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((11637150902 : Int)+1) * 12031907105161740560489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5290555095746292471566 rfl
  have hBridge5 : (rdn q11EdgeS000G014082E0AtanRatio) = N3.frac (11637150902) 1099511627776 := root129_rdn_cert (11637150902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11637150902 : Int) * 549755813888 = (5818575451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082E0AtanRatio) = q11EdgeS000G014082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082E0AtanUp_exact : rup q11EdgeS000G014082E0AtanRatio = q11EdgeS000G014082E0AtanUp := by
  have hBridge1 : q11EdgeS000G014082E0AtanRatio = N3.frac (127344827550000000000) (12031907105161740560489) := rfl
  have hInt2 : 0 < (12031907105161740560489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11637150903 : Int)-1) * 12031907105161740560489 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6741352009415448088921 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (11637150903 : Int) * 12031907105161740560489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5290555095746292471567 rfl
  have hBridge5 : (rup q11EdgeS000G014082E0AtanRatio) = N3.frac (11637150903) 1099511627776 := root129_rup_cert (11637150903 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082E0AtanUp = N3.frac (11637150903) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11637150903 : Int) * 1099511627776 = (11637150903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082E0AtanRatio) = q11EdgeS000G014082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082E0AtanH0 : Rat := ((8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G014082E0AtanH1 : Rat := ((9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G014082E0AtanH2 : Rat := ((19130110208745108607192680326465740064081043301002084740897889668748710317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G014082E0AtanH3 : Rat := ((9042253566572475304852347355506302121652223305039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G014082E0AtanH4 : Rat := ((3324241301557719411761375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G014082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082E0AtanP1 : Rat := ((33855820278979853401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G014082E0AtanP2 : Rat := ((1146216566762583478571046243643451266801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G014082E0AtanP3 : Rat := ((38806102085103338746698266860243936282428394345830718240201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G014082E0AtanP4 : Rat := ((1313812417921003988773611986621909424320994781032520934090632890033811684773601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G014082E0AtanP5 : Rat := ((44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G014082E0AtanP6 : Rat := ((1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G014082E0AtanH6_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 6 0 = q11EdgeS000G014082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082E0AtanH5_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 5 1 = q11EdgeS000G014082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33855820278979853401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH6)) = q11EdgeS000G014082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E0AtanDown ^ 2) 5 0 q11EdgeS000G014082E0AtanH6 q11EdgeS000G014082E0AtanH5 q11EdgeS000G014082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38cdc469c4ace426 : q11EdgeS000G014082E0AtanH4 = N3.frac (3324241301557719411761375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanH4_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 4 2 = q11EdgeS000G014082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH4 = N3.frac (3324241301557719411761375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38cdc469c4ace426
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33855820278979853401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-33855820278979853401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH5) = N3.frac (-33855820278979853401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-33855820278979853401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324241301557719411761375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH5)) = N3.frac (3324241301557719411761375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324241301557719411761375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324241301557719411761375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH5)) = q11EdgeS000G014082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E0AtanDown ^ 2) 4 1 q11EdgeS000G014082E0AtanH5 q11EdgeS000G014082E0AtanH4 q11EdgeS000G014082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8bd655f72a74d62 : q11EdgeS000G014082E0AtanH3 = N3.frac (9042253566572475304852347355506302121652223305039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanH3_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 3 3 = q11EdgeS000G014082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH3 = N3.frac (9042253566572475304852347355506302121652223305039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8bd655f72a74d62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E0AtanH4 = N3.frac (3324241301557719411761375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38cdc469c4ace426
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-33855820278979853401 : Int) * (3324241301557719411761375 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-112544916069500218993220989385580352694186375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH4) = N3.frac (-112544916069500218993220989385580352694186375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-112544916069500218993220989385580352694186375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042253566572475304852347355506302121652223305039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH4)) = N3.frac (9042253566572475304852347355506302121652223305039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042253566572475304852347355506302121652223305039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042253566572475304852347355506302121652223305039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH4)) = q11EdgeS000G014082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E0AtanDown ^ 2) 3 2 q11EdgeS000G014082E0AtanH4 q11EdgeS000G014082E0AtanH3 q11EdgeS000G014082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5474be7e50344001 : q11EdgeS000G014082E0AtanH2 = N3.frac (19130110208745108607192680326465740064081043301002084740897889668748710317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanH2_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 2 4 = q11EdgeS000G014082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH2 = N3.frac (19130110208745108607192680326465740064081043301002084740897889668748710317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5474be7e50344001
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E0AtanH3 = N3.frac (9042253566572475304852347355506302121652223305039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8bd655f72a74d62
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-33855820278979853401 : Int) * (9042253566572475304852347355506302121652223305039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-306132911666842315292584753234898022686153970845358002525495924587639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH3) = N3.frac (-306132911666842315292584753234898022686153970845358002525495924587639) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-306132911666842315292584753234898022686153970845358002525495924587639 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130110208745108607192680326465740064081043301002084740897889668748710317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH3)) = N3.frac (19130110208745108607192680326465740064081043301002084740897889668748710317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130110208745108607192680326465740064081043301002084740897889668748710317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130110208745108607192680326465740064081043301002084740897889668748710317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH3)) = q11EdgeS000G014082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E0AtanDown ^ 2) 2 3 q11EdgeS000G014082E0AtanH3 q11EdgeS000G014082E0AtanH2 q11EdgeS000G014082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4bc1131333e1542f : q11EdgeS000G014082E0AtanH1 = N3.frac (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanH1_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 1 5 = q11EdgeS000G014082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH1 = N3.frac (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4bc1131333e1542f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E0AtanH2 = N3.frac (19130110208745108607192680326465740064081043301002084740897889668748710317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5474be7e50344001
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33855820278979853401 : Int) * (19130110208745108607192680326465740064081043301002084740897889668748710317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-647665573144352164466249997860802583413985250937234206509280308416088290622282595344476238117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH2) = N3.frac (-647665573144352164466249997860802583413985250937234206509280308416088290622282595344476238117) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-647665573144352164466249997860802583413985250937234206509280308416088290622282595344476238117 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH2)) = N3.frac (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH2)) = q11EdgeS000G014082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E0AtanDown ^ 2) 1 4 q11EdgeS000G014082E0AtanH2 q11EdgeS000G014082E0AtanH1 q11EdgeS000G014082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bac5b744f9183418 : q11EdgeS000G014082E0AtanH0 = N3.frac (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanH0_exact : hsum (-q11EdgeS000G014082E0AtanDown ^ 2) 0 6 = q11EdgeS000G014082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge8 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (-33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082E0AtanH0 = N3.frac (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bac5b744f9183418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E0AtanH1 = N3.frac (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4bc1131333e1542f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33855820278979853401 : Int) * (9636325094148149183641198088384298151971756808975367255202994848733239315133752073953566501932763 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-326245690537303354184331529292382159140941382995800351886418174936307035665848860832262430146110969420966604898876963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH1) = N3.frac (-326245690537303354184331529292382159140941382995800351886418174936307035665848860832262430146110969420966604898876963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-326245690537303354184331529292382159140941382995800351886418174936307035665848860832262430146110969420966604898876963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH1)) = N3.frac (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082E0AtanDown ^ 2)) * q11EdgeS000G014082E0AtanH1)) = q11EdgeS000G014082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E0AtanDown ^ 2) 0 5 q11EdgeS000G014082E0AtanH1 q11EdgeS000G014082E0AtanH0 q11EdgeS000G014082E0AtanH1_exact hBridge33
theorem q11EdgeS000G014082E0AtanP0_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd7ec9fc484694d8 : q11EdgeS000G014082E0AtanP1 = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanP1_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP1 = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd7ec9fc484694d8
  have hBridge2 : q11EdgeS000G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge10 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33855820278979853401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0AtanP0 * (q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33855820278979853401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (33855820278979853401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E0AtanP0 * (q11EdgeS000G014082E0AtanDown ^ 2)) = q11EdgeS000G014082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0AtanDown ^ 2) 0 q11EdgeS000G014082E0AtanP0 q11EdgeS000G014082E0AtanP1 q11EdgeS000G014082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1bd2822369e79b98 : q11EdgeS000G014082E0AtanP2 = N3.frac (1146216566762583478571046243643451266801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanP2_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP2 = N3.frac (1146216566762583478571046243643451266801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1bd2822369e79b98
  have hBridge2 : q11EdgeS000G014082E0AtanP1 = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd7ec9fc484694d8
  have hBridge3 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge10 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33855820278979853401 : Int) * (33855820278979853401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1146216566762583478571046243643451266801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0AtanP1 * (q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (1146216566762583478571046243643451266801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1146216566762583478571046243643451266801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1146216566762583478571046243643451266801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E0AtanP1 * (q11EdgeS000G014082E0AtanDown ^ 2)) = q11EdgeS000G014082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0AtanDown ^ 2) 1 q11EdgeS000G014082E0AtanP1 q11EdgeS000G014082E0AtanP2 q11EdgeS000G014082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e24d6af0a70a59b6 : q11EdgeS000G014082E0AtanP3 = N3.frac (38806102085103338746698266860243936282428394345830718240201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanP3_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP3 = N3.frac (38806102085103338746698266860243936282428394345830718240201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e24d6af0a70a59b6
  have hBridge2 : q11EdgeS000G014082E0AtanP2 = N3.frac (1146216566762583478571046243643451266801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1bd2822369e79b98
  have hBridge3 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge10 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1146216566762583478571046243643451266801 : Int) * (33855820278979853401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (38806102085103338746698266860243936282428394345830718240201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0AtanP2 * (q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (38806102085103338746698266860243936282428394345830718240201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38806102085103338746698266860243936282428394345830718240201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (38806102085103338746698266860243936282428394345830718240201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E0AtanP2 * (q11EdgeS000G014082E0AtanDown ^ 2)) = q11EdgeS000G014082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0AtanDown ^ 2) 2 q11EdgeS000G014082E0AtanP2 q11EdgeS000G014082E0AtanP3 q11EdgeS000G014082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83569a3721b55a5d : q11EdgeS000G014082E0AtanP4 = N3.frac (1313812417921003988773611986621909424320994781032520934090632890033811684773601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanP4_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP4 = N3.frac (1313812417921003988773611986621909424320994781032520934090632890033811684773601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83569a3721b55a5d
  have hBridge2 : q11EdgeS000G014082E0AtanP3 = N3.frac (38806102085103338746698266860243936282428394345830718240201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e24d6af0a70a59b6
  have hBridge3 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge10 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38806102085103338746698266860243936282428394345830718240201 : Int) * (33855820278979853401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1313812417921003988773611986621909424320994781032520934090632890033811684773601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0AtanP3 * (q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (1313812417921003988773611986621909424320994781032520934090632890033811684773601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1313812417921003988773611986621909424320994781032520934090632890033811684773601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1313812417921003988773611986621909424320994781032520934090632890033811684773601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E0AtanP3 * (q11EdgeS000G014082E0AtanDown ^ 2)) = q11EdgeS000G014082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0AtanDown ^ 2) 3 q11EdgeS000G014082E0AtanP3 q11EdgeS000G014082E0AtanP4 q11EdgeS000G014082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2e6bf91f9fa35fe : q11EdgeS000G014082E0AtanP5 = N3.frac (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanP5_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP5 = N3.frac (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2e6bf91f9fa35fe
  have hBridge2 : q11EdgeS000G014082E0AtanP4 = N3.frac (1313812417921003988773611986621909424320994781032520934090632890033811684773601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83569a3721b55a5d
  have hBridge3 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge10 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1313812417921003988773611986621909424320994781032520934090632890033811684773601 : Int) * (33855820278979853401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0AtanP4 * (q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E0AtanP4 * (q11EdgeS000G014082E0AtanDown ^ 2)) = q11EdgeS000G014082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0AtanDown ^ 2) 4 q11EdgeS000G014082E0AtanP4 q11EdgeS000G014082E0AtanP5 q11EdgeS000G014082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21159ae9f89ee7c2 : q11EdgeS000G014082E0AtanP6 = N3.frac (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanP6_exact : (q11EdgeS000G014082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G014082E0AtanP6 = N3.frac (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_21159ae9f89ee7c2
  have hBridge2 : q11EdgeS000G014082E0AtanP5 = N3.frac (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2e6bf91f9fa35fe
  have hBridge3 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5818575451 : Int) * (5818575451 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33855820278979853401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E0AtanDown ^ 2) = (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanDown) := pow_two q11EdgeS000G014082E0AtanDown
  have hBridge10 : (q11EdgeS000G014082E0AtanDown ^ 2) = N3.frac (33855820278979853401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44480197101425481011216466155712295331151885939347870869743116417132869222533513959200030854867001 : Int) * (33855820278979853401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082E0AtanP5 * (q11EdgeS000G014082E0AtanDown ^ 2)) = N3.frac (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E0AtanP5 * (q11EdgeS000G014082E0AtanDown ^ 2)) = q11EdgeS000G014082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E0AtanDown ^ 2) 5 q11EdgeS000G014082E0AtanP5 q11EdgeS000G014082E0AtanP6 q11EdgeS000G014082E0AtanP5_exact hBridge19
def q11EdgeS000G014082E0AtanSeries : QI := ⟨((15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Rat) / (3465 * 2 ^ 507)), ((15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G014082E0AtanShifted : QI := ⟨((15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Rat) / (3465 * 2 ^ 507)), ((15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G014082E0AtanPositive : QI := ⟨((43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517 : Rat) / (66089630126953125 * 2 ^ 507)), ((43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS000G014082E0AtanValue : QI := ⟨((1715472109775 : Rat) / 1099511627776), ((1715472109777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fa50dba81fb4e50d : q11EdgeS000G014082E0AtanSeries.lo = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_141e40c670cb0cbd : q11EdgeS000G014082E0AtanSeries.hi = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanSeries_exact : atser q11EdgeS000G014082E0AtanRatio = q11EdgeS000G014082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082E0AtanRatio q11EdgeS000G014082E0AtanDown q11EdgeS000G014082E0AtanUp q11EdgeS000G014082E0AtanH0 q11EdgeS000G014082E0AtanP6 q11EdgeS000G014082E0AtanSeries
    q11EdgeS000G014082E0AtanDown_exact q11EdgeS000G014082E0AtanUp_exact q11EdgeS000G014082E0AtanH0_exact q11EdgeS000G014082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0AtanDown = N3.frac (5818575451) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082E0AtanUp = N3.frac (11637150903) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082E0AtanH0 = N3.frac (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bac5b744f9183418
  have hBridge7 : q11EdgeS000G014082E0AtanP6 = N3.frac (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_21159ae9f89ee7c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5818575451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5818575451 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5818575451 : Int) * (8737462648421902406760815601078555415255342039235421652732327127150594953011555576326395422253132781535856856525540639197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (50839585670137125234696298085173491661747844086103503238222165696139807373637535795734921167240857510487882781629539917734512552847 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanH0) = N3.frac (50839585670137125234696298085173491661747844086103503238222165696139807373637535795734921167240857510487882781629539917734512552847) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5818575451 : Int) * (1505913559039461695132428479838966407316212833241062321373208588439908321062238813011068158763835012921292646332520401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8762271665955050959552394546804258370823782785787601988303224101798812945623369000485580579871020912798101187137228388215275851 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) = N3.frac (8762271665955050959552394546804258370823782785787601988303224101798812945623369000485580579871020912798101187137228388215275851) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8762271665955050959552394546804258370823782785787601988303224101798812945623369000485580579871020912798101187137228388215275851 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (674020897381157766119414965138789105447983291214430922177171084753754841971028384652736967682386224061392399010556029862713527 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) / (13 : Rat)) = N3.frac (674020897381157766119414965138789105447983291214430922177171084753754841971028384652736967682386224061392399010556029862713527) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((50839585670137125234696298085173491661747844086103503238222165696139807373637535795734921167240857510487882781629539917734512552847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (674020897381157766119414965138789105447983291214430922177171084753754841971028384652736967682386224061392399010556029862713527 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanH0) - ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) / (13 : Rat))) = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((50839585670137125234696298085173491661747844086103503238222165696139807373637535795734921167240857510487882781629539917734512552847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (674020897381157766119414965138789105447983291214430922177171084753754841971028384652736967682386224061392399010556029862713527 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (15365321943784670137375277930186707312449919905429960362325727974092745108188474805951765894865761788161885967303051325480382827063050981398660998026691823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanH0) + ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) / (13 : Rat))) = N3.frac (15365321943784670137375277930186707312449919905429960362325727974092745108188474805951765894865761788161885967303051325480382827063050981398660998026691823) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11637150903 : Int) * 549755813888 - (5818575451 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G014082E0AtanUp - q11EdgeS000G014082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((15365321943784670137375277930186707312449919905429960362325727974092745108188474805951765894865761788161885967303051325480382827063050981398660998026691823 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanH0) + ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G014082E0AtanUp - q11EdgeS000G014082E0AtanDown)) = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082E0AtanSeries.lo = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa50dba81fb4e50d
  have hBridge52 : q11EdgeS000G014082E0AtanSeries.hi = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_141e40c670cb0cbd
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanH0) - ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) / (13 : Rat))) = q11EdgeS000G014082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanH0) + ((q11EdgeS000G014082E0AtanDown * q11EdgeS000G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G014082E0AtanUp - q11EdgeS000G014082E0AtanDown)) = q11EdgeS000G014082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99a76b822d58f76c : q11EdgeS000G014082E0AtanShifted.lo = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21acd400cc3d7c56 : q11EdgeS000G014082E0AtanShifted.hi = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanShifted_exact : atanS q11EdgeS000G014082E0AtanReduced = q11EdgeS000G014082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082E0AtanReduced q11EdgeS000G014082E0AtanRatio q11EdgeS000G014082E0AtanIndex q11EdgeS000G014082E0AtanSeries q11EdgeS000G014082E0AtanShifted
    q11EdgeS000G014082E0AtanIndex_exact q11EdgeS000G014082E0AtanRatio_exact q11EdgeS000G014082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0AtanSeries.lo = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa50dba81fb4e50d
  have hBridge5 : q11EdgeS000G014082E0AtanSeries.hi = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_141e40c670cb0cbd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082E0AtanSeries.lo) = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082E0AtanSeries.hi) = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082E0AtanShifted.lo = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99a76b822d58f76c
  have hBridge17 : q11EdgeS000G014082E0AtanShifted.hi = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21acd400cc3d7c56
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082E0AtanSeries.lo) = q11EdgeS000G014082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082E0AtanSeries.hi) = q11EdgeS000G014082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2323cb564d669727 : q11EdgeS000G014082E0AtanPositive.lo = N3.frac (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbc3009f09cc3ede : q11EdgeS000G014082E0AtanPositive.hi = N3.frac (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E0AtanPositive_exact : atanP q11EdgeS000G014082E0AtanMagnitude = q11EdgeS000G014082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082E0AtanMagnitude q11EdgeS000G014082E0AtanReduced q11EdgeS000G014082E0AtanShifted q11EdgeS000G014082E0AtanPositive
    q11EdgeS000G014082E0AtanReduced_exact q11EdgeS000G014082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0AtanMagnitude = N3.frac (12031907105161740560489) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (12031907105161740560489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11904562277611740560488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS000G014082E0AtanShifted.lo = N3.frac (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99a76b822d58f76c
  have hBridge24 : q11EdgeS000G014082E0AtanShifted.hi = N3.frac (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21acd400cc3d7c56
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (15365321945105087462429588609109709558694221815759415021057920971862151707932360679366132090387839503874166201686449801595577400834135849041328711477167343 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082E0AtanShifted.hi) = N3.frac (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (15365321943784670137375273259221888461026600697884251950517227219568536992182184118156148551344706928935180323835865286543850081613725838245374049421949713 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082E0AtanShifted.lo) = N3.frac (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082E0AtanPositive.lo = N3.frac (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2323cb564d669727
  have hBridge46 : q11EdgeS000G014082E0AtanPositive.hi = N3.frac (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbc3009f09cc3ede
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082E0AtanShifted.hi) = q11EdgeS000G014082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082E0AtanShifted.lo) = q11EdgeS000G014082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082E0AtanValue_exact : atanI q11EdgeS000G014082E0AtanArgument = q11EdgeS000G014082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082E0AtanArgument q11EdgeS000G014082E0AtanMagnitude q11EdgeS000G014082E0AtanPositive q11EdgeS000G014082E0AtanValue
    q11EdgeS000G014082E0AtanMagnitude_exact q11EdgeS000G014082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0AtanArgument = N3.frac (12031907105161740560489) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (12031907105161740560489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031907105161740560489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082E0AtanPositive.lo = N3.frac (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2323cb564d669727
  have hBridge10 : q11EdgeS000G014082E0AtanPositive.hi = N3.frac (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbc3009f09cc3ede
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1715472109775 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26014274526313803788501629941583461504698172470908712156445357504220455235923324102322009031163972043293557566081838395575995978634185598628909720390977364784712559624192 rfl
  have hInt13 : (43204099548256316454012672999087529990279343118268517125676387501506426862794872322826760946245654027429114380844304177833485074523945318491357003554452680506575213589517 : Int) * 1099511627776 < ((1715472109775 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1676883814409173700745690125573840893814192493786647940135708390440442236103524854393154225450427137682571243737486912155785744831373207352006656799422635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS000G014082E0AtanPositive.lo) = N3.frac (1715472109775) 1099511627776 := root129_rdn_cert (1715472109775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1715472109777 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26014274678547654656790148820023260852556123329485919115942819251940322191741474769347102044403896570686935136536636598838906712607423112913947268285819016168480067026943 rfl
  have hInt17 : (43204099548281501415947971658640262559184389020321588089545412143565728528919374953043358881844983763525460771274611748747744672873357992904389437067548022716106260319219 : Int) * 1099511627776 ≤ (1715472109777 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1676883662175322832457171247134041545956241635209440980638246642720575280285374187368061212210502610289193673282688708892875010858135693066969108904580983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS000G014082E0AtanPositive.hi) = N3.frac (1715472109777) 1099511627776 := root129_rup_cert (1715472109777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082E0AtanValue.lo = N3.frac (1715472109775) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082E0AtanValue.hi = N3.frac (1715472109777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715472109775 : Int) * 1099511627776 = (1715472109775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082E0AtanPositive.lo) = q11EdgeS000G014082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715472109777 : Int) * 1099511627776 = (1715472109777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082E0AtanPositive.hi) = q11EdgeS000G014082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082E0 : EV := ⟨⟨((-278917843327 : Rat) / 1099511627776), ((-139458921537 : Rat) / 549755813888)⟩, ⟨((1930866560851 : Rat) / 2199023255552), ((1930866561061 : Rat) / 2199023255552)⟩, ⟨((1715472109775 : Rat) / 1099511627776), ((1715472109777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082E0AtU_exact : edge q11EdgeS000G014082E0U q11EdgeS000G014082Y = q11EdgeS000G014082E0 := by
  refine q11Edge082_exact q11EdgeS000G014082E0U q11EdgeS000G014082Y q11EdgeS000G014082E0LogArgument q11EdgeS000G014082E0AtanArgument q11EdgeS000G014082E0LogValue q11EdgeS000G014082E0AtanValue q11EdgeS000G014082E0
    q11EdgeS000G014082E0LogArgument_exact q11EdgeS000G014082E0AtanArgument_exact q11EdgeS000G014082E0LogValue_exact q11EdgeS000G014082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E0U = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (12031907105161740560489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031907105161740560489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082E0LogValue.lo = N3.frac (1930866560851) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082E0LogValue.hi = N3.frac (1930866561061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930866560851 : Int) * (2199023255552 : Int) = (1930866560851 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) = N3.frac (1930866560851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930866561061 : Int) * (2199023255552 : Int) = (1930866561061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) = N3.frac (1930866561061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082E0AtanValue.lo = N3.frac (1715472109775) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082E0AtanValue.hi = N3.frac (1715472109777) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930866560851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268156694701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268156694701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031907105161740560489 : Int) * (-268156694701 : Int) * (10996476317105228023692903055360000 : Int) = (-3226436440269649564704817396268789 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3226436440269649564704817396268789) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1715472109775 : Int) * (8590997122738459393510080512 : Int) = (341338281228331319220703125 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.lo) = N3.frac (341338281228331319220703125) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3226436440269649564704817396268789 : Int) * 8590997122738459393510080512 + (341338281228331319220703125 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (-2789523440297385476102317396268789 : Int) * 10996476317105228023692903055360000 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.lo)) = N3.frac (-2789523440297385476102317396268789) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930866561061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268156694491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268156694491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031907105161740560489 : Int) * (-268156694491 : Int) * (10996476317105228023692903055360000 : Int) = (-3226436437742949072620851878566099 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3226436437742949072620851878566099) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1715472109777 : Int) * (8590997122738459393510080512 : Int) = (341338281228729271806796875 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.hi) = N3.frac (341338281228729271806796875) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3226436437742949072620851878566099 : Int) * 8590997122738459393510080512 + (341338281228729271806796875 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (-2789523437770175604708151878566099 : Int) * 10996476317105228023692903055360000 * 8590997122738459393510080512 := rfl
  have hBridge77 : ((q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.hi)) = N3.frac (-2789523437770175604708151878566099) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-278917843327 : Int) * 10996476317105228023692903055360000 ≤ (-2789523440297385476102317396268789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2736101738787230059401865368436736 rfl
  have hInt80 : (-2789523440297385476102317396268789 : Int) * 1099511627776 < ((-278917843327 : Int)+1) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8260374578317997964291037686923263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.lo))) = N3.frac (-278917843327) 1099511627776 := root129_rdn_cert (-278917843327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-278917843074 : Int)-1) * 10996476317105228023692903055360000 < (-2789523437770175604708151878566099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10320709256444314967244721331634175 rfl
  have hInt84 : (-2789523437770175604708151878566099 : Int) * 1099511627776 ≤ (-278917843074 : Int) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675767060660913056448181723725824 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.hi))) = N3.frac (-278917843074) 1099511627776 := root129_rup_cert (-278917843074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082E0.g.lo = N3.frac (-278917843327) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-278917843327 : Int) * 1099511627776 = (-278917843327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.lo))) = q11EdgeS000G014082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082E0.g.hi = N3.frac (-139458921537) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-278917843074 : Int) * 549755813888 = (-139458921537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E0AtanValue.hi))) = q11EdgeS000G014082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082E0.l.lo = N3.frac (1930866560851) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930866560851 : Int) * 2199023255552 = (1930866560851 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.lo) = q11EdgeS000G014082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082E0.l.hi = N3.frac (1930866561061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930866561061 : Int) * 2199023255552 = (1930866561061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E0LogValue.hi) = q11EdgeS000G014082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082E0.a.lo = N3.frac (1715472109775) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715472109775 : Int) * 1099511627776 = (1715472109775 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082E0AtanValue.lo = q11EdgeS000G014082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082E0.a.hi = N3.frac (1715472109777) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715472109777 : Int) * 1099511627776 = (1715472109777 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082E0AtanValue.hi = q11EdgeS000G014082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082E0_exact : edge (q11EdgeS000G014082X) q11EdgeS000G014082Y = q11EdgeS000G014082E0 := by
  rw [q11EdgeS000G014082E0U_exact]
  exact q11EdgeS000G014082E0AtU_exact

end Li2Lean.P0.Q11Data
end
