/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G018.Coordinates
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
def q11EdgeS000G018082P03U : Rat := ((3562487805402345951 : Rat) / 2000402727809151250)
def q11EdgeS000G018082P03LogArgument : Rat := ((12695543253448363253069137374286094401 : Rat) / 4001611073426293263765643245376562500)
def q11EdgeS000G018082P03AtanArgument : Rat := ((3562487805402345951 : Rat) / 64991459500000000)
theorem q11EdgeS000G018082P03U_exact : q11EdgeS000G018082X - pinnedEdge 3 = q11EdgeS000G018082P03U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (20 : Int) * 8001610911236605000) * (2000402727809151250 : Int) = (3562487805402345951 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 3) = N3.frac (3562487805402345951) (2000402727809151250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P03U = N3.frac (3562487805402345951) (2000402727809151250) := rfl
  have hInt9 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3562487805402345951 : Int) * 2000402727809151250 = (3562487805402345951 : Int) * 2000402727809151250 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 3) = q11EdgeS000G018082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P03LogArgument_exact : q11EdgeS000G018082P03U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P03LogArgument := by
  have hBridge1 : q11EdgeS000G018082P03U = N3.frac (3562487805402345951) (2000402727809151250) := rfl
  have hInt2 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3562487805402345951 : Int) * (3562487805402345951 : Int) * (4001611073426293263765643245376562500 : Int) = (12691319363640423112819137374286094401 : Int) * 2000402727809151250 * 2000402727809151250 := rfl
  have hBridge6 : (q11EdgeS000G018082P03U * q11EdgeS000G018082P03U) = N3.frac (12691319363640423112819137374286094401) (4001611073426293263765643245376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03U ^ 2) = (q11EdgeS000G018082P03U * q11EdgeS000G018082P03U) := pow_two q11EdgeS000G018082P03U
  have hBridge8 : (q11EdgeS000G018082P03U ^ 2) = N3.frac (12691319363640423112819137374286094401) (4001611073426293263765643245376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt10 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51993167600000 : Int) * (51993167600000 : Int) * (2561031086992827688810011677041 : Int) = (2703289477081689760000000000 : Int) * 1600322182247321 * 1600322182247321 := rfl
  have hBridge14 : (q11EdgeS000G018082Y * q11EdgeS000G018082Y) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G018082Y ^ 2) = (q11EdgeS000G018082Y * q11EdgeS000G018082Y) := pow_two q11EdgeS000G018082Y
  have hBridge16 : (q11EdgeS000G018082Y ^ 2) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := hBridge15.trans hBridge14
  have hInt17 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12691319363640423112819137374286094401 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 4001611073426293263765643245376562500) * (4001611073426293263765643245376562500 : Int) = (12695543253448363253069137374286094401 : Int) * 4001611073426293263765643245376562500 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P03U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (12695543253448363253069137374286094401) (4001611073426293263765643245376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P03LogArgument = N3.frac (12695543253448363253069137374286094401) (4001611073426293263765643245376562500) := rfl
  have hInt23 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12695543253448363253069137374286094401 : Int) * 4001611073426293263765643245376562500 = (12695543253448363253069137374286094401 : Int) * 4001611073426293263765643245376562500 := rfl
  have hBridge26 : ((q11EdgeS000G018082P03U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P03AtanArgument_exact : q11EdgeS000G018082P03U / q11EdgeS000G018082Y = q11EdgeS000G018082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P03U = N3.frac (3562487805402345951) (2000402727809151250) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64991459500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3562487805402345951 : Int) * 1600322182247321 * (64991459500000000 : Int) = (3562487805402345951 : Int) * 2000402727809151250 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P03U / q11EdgeS000G018082Y) = N3.frac (3562487805402345951) (64991459500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P03AtanArgument = N3.frac (3562487805402345951) (64991459500000000) := rfl
  have hInt10 : (64991459500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64991459500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3562487805402345951 : Int) * 64991459500000000 = (3562487805402345951 : Int) * 64991459500000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P03U / q11EdgeS000G018082Y) = q11EdgeS000G018082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P03LogK : Int := 2
def q11EdgeS000G018082P03LogDown : Rat := ((872079843091 : Rat) / 1099511627776)
def q11EdgeS000G018082P03LogUp : Rat := ((218019960773 : Rat) / 274877906944)
def q11EdgeS000G018082P03LogY : Rat := ((-227431784685 : Rat) / 1971591470867)
theorem q11EdgeS000G018082P03LogK_exact : logRed q11EdgeS000G018082P03LogArgument = q11EdgeS000G018082P03LogK := by
  have hBridge1 : q11EdgeS000G018082P03LogArgument = N3.frac (12695543253448363253069137374286094401) (4001611073426293263765643245376562500) := rfl
  have hInt2 : (4001611073426293263765643245376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1207293718079223983434249175208734399 : Int) * 12695543253448363253069137374286094401 + (3830269692943361198237304843211967904 : Int) * 4001611073426293263765643245376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P03LogArgument.num = (12695543253448363253069137374286094401 : Int) ∧ q11EdgeS000G018082P03LogArgument.den = (4001611073426293263765643245376562500 : Nat) := N3.canonical hInt2 (-1207293718079223983434249175208734399) (3830269692943361198237304843211967904) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12695543253448363253069137374286094401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12695543253448363253069137374286094401 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12695543253448363253069137374286094401 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 4001611073426293263765643245376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4001611073426293263765643245376562500 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4001611073426293263765643245376562500 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12695543253448363253069137374286094401 : Int) * 1 * (16006444293705173055062572981506250000 : Int) = (12695543253448363253069137374286094401 : Int) * 4001611073426293263765643245376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P03LogArgument / pow2z (2 : Int)) = N3.frac (12695543253448363253069137374286094401) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16006444293705173055062572981506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16006444293705173055062572981506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12695543253448363253069137374286094401 : Int) * 3 ≤ (4 : Int) * 16006444293705173055062572981506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25939147414475602461042879803166716797 rfl
  have hBridge42 : (q11EdgeS000G018082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16006444293705173055062572981506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16006444293705173055062572981506249999 rfl
  have hInt45 : (2 : Int) * 16006444293705173055062572981506250000 ≤ (12695543253448363253069137374286094401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6073741172934743649082266159845783203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 121 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12695543253448363253069137374286094401 : Int) - (Nat.log2 4001611073426293263765643245376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G018082P03LogDown_exact : rdn (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK) = q11EdgeS000G018082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogArgument = N3.frac (12695543253448363253069137374286094401) (4001611073426293263765643245376562500) := rfl
  have hInt10 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12695543253448363253069137374286094401 : Int) * 1 * (16006444293705173055062572981506250000 : Int) = (12695543253448363253069137374286094401 : Int) * 4001611073426293263765643245376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK) = N3.frac (12695543253448363253069137374286094401) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16006444293705173055062572981506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872079843091 : Int) * 16006444293705173055062572981506250000 ≤ (12695543253448363253069137374286094401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385168671020113370755675929290932176 rfl
  have hInt18 : (12695543253448363253069137374286094401 : Int) * 1099511627776 < ((872079843091 : Int)+1) * 16006444293705173055062572981506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15621275622685059684306897052215317823 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK)) = N3.frac (872079843091) 1099511627776 := root129_rdn_cert (872079843091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P03LogDown = N3.frac (872079843091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872079843091 : Int) * 1099511627776 = (872079843091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK)) = q11EdgeS000G018082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P03LogUp_exact : rup (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK) = q11EdgeS000G018082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogArgument = N3.frac (12695543253448363253069137374286094401) (4001611073426293263765643245376562500) := rfl
  have hInt10 : (4001611073426293263765643245376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12695543253448363253069137374286094401 : Int) * 1 * (16006444293705173055062572981506250000 : Int) = (12695543253448363253069137374286094401 : Int) * 4001611073426293263765643245376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK) = N3.frac (12695543253448363253069137374286094401) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16006444293705173055062572981506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872079843092 : Int)-1) * 16006444293705173055062572981506250000 < (12695543253448363253069137374286094401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385168671020113370755675929290932175 rfl
  have hInt18 : (12695543253448363253069137374286094401 : Int) * 1099511627776 ≤ (872079843092 : Int) * 16006444293705173055062572981506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15621275622685059684306897052215317824 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK)) = N3.frac (872079843092) 1099511627776 := root129_rup_cert (872079843092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P03LogUp = N3.frac (218019960773) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872079843092 : Int) * 274877906944 = (218019960773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P03LogArgument / pow2z q11EdgeS000G018082P03LogK)) = q11EdgeS000G018082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P03LogY_exact : logCoordinate q11EdgeS000G018082P03LogDown = q11EdgeS000G018082P03LogY := by
  have hBridge1 : q11EdgeS000G018082P03LogDown = N3.frac (872079843091) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872079843091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227431784685 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P03LogDown - (1 : Rat)) = N3.frac (-227431784685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872079843091 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971591470867 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P03LogDown + (1 : Rat)) = N3.frac (1971591470867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227431784685 : Int) * 1099511627776 * (1971591470867 : Int) = (-227431784685 : Int) * 1099511627776 * (1971591470867 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P03LogDown - (1 : Rat)) / (q11EdgeS000G018082P03LogDown + (1 : Rat))) = N3.frac (-227431784685) (1971591470867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P03LogDown = ((q11EdgeS000G018082P03LogDown - (1 : Rat)) / (q11EdgeS000G018082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P03LogDown = N3.frac (-227431784685) (1971591470867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt23 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227431784685 : Int) * 1971591470867 = (-227431784685 : Int) * 1971591470867 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P03LogDown = q11EdgeS000G018082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P03LogH0 : Rat := ((9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764 : Rat) / 9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939)
def q11EdgeS000G018082P03LogH1 : Rat := ((2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691 : Rat) / 7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753)
def q11EdgeS000G018082P03LogH2 : Rat := ((652297045988472596647651639152368151842898205104918285695673741059503815584 : Rat) / 3230459300152135394719024667078112095436281553900035587193855989284932967295)
def q11EdgeS000G018082P03LogH3 : Rat := ((167950197176888236409614144787505085662266392158631 : Rat) / 1163478729654865669466841750672146314155397351039517)
def q11EdgeS000G018082P03LogH4 : Rat := ((43224429158115543411991604 : Rat) / 384830119871554550463437211)
def q11EdgeS000G018082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P03LogP1 : Rat := ((51725216685004200549225 : Rat) / 3887172927995500509731689)
def q11EdgeS000G018082P03LogP2 : Rat := ((2675498041110636937862718285282863791648100625 : Rat) / 15110113372141112590478464294443458625394770792721)
def q11EdgeS000G018082P03LogP3 : Rat := ((138390715916751972230537060393496371754788336359214716115553065765625 : Rat) / 58735623639129734449436812128692947189750573707273374312615563441544235769)
def q11EdgeS000G018082P03LogP4 : Rat := ((7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625 : Rat) / 228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841)
def q11EdgeS000G018082P03LogP5 : Rat := ((370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625 : Rat) / 887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449)
def q11EdgeS000G018082P03LogP6 : Rat := ((19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625 : Rat) / 3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361)
theorem q11EdgeS000G018082P03LogH6_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 6 0 = q11EdgeS000G018082P03LogH6 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P03LogH5_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 5 1 = q11EdgeS000G018082P03LogH5 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51725216685004200549225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887172927995500509731689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH6)) = q11EdgeS000G018082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 5 0 q11EdgeS000G018082P03LogH6 q11EdgeS000G018082P03LogH5 q11EdgeS000G018082P03LogH6_exact hBridge32
theorem q11EdgeS000G018082P03LogH4_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 4 2 = q11EdgeS000G018082P03LogH4 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH4 = N3.frac (43224429158115543411991604) (384830119871554550463437211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42758902207950505607048579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51725216685004200549225 : Int) * (1 : Int) * (42758902207950505607048579 : Int) = (51725216685004200549225 : Int) * 3887172927995500509731689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH5) = N3.frac (51725216685004200549225) (42758902207950505607048579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42758902207950505607048579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384830119871554550463437211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42758902207950505607048579 + (51725216685004200549225 : Int) * 9) * (384830119871554550463437211 : Int) = (43224429158115543411991604 : Int) * 9 * 42758902207950505607048579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH5)) = N3.frac (43224429158115543411991604) (384830119871554550463437211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384830119871554550463437211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384830119871554550463437211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43224429158115543411991604 : Int) * 384830119871554550463437211 = (43224429158115543411991604 : Int) * 384830119871554550463437211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH5)) = q11EdgeS000G018082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 4 1 q11EdgeS000G018082P03LogH5 q11EdgeS000G018082P03LogH4 q11EdgeS000G018082P03LogH5_exact hBridge32
theorem q11EdgeS000G018082P03LogH3_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 3 3 = q11EdgeS000G018082P03LogH3 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH3 = N3.frac (167950197176888236409614144787505085662266392158631) (1163478729654865669466841750672146314155397351039517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P03LogH4 = N3.frac (43224429158115543411991604) (384830119871554550463437211) := rfl
  have hInt19 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384830119871554550463437211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166211247093552238495263107238878044879342478719931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51725216685004200549225 : Int) * (43224429158115543411991604 : Int) * (166211247093552238495263107238878044879342478719931 : Int) = (248421440476571130621576792661005826131987634100 : Int) * 3887172927995500509731689 * 384830119871554550463437211 := rfl
  have hBridge23 : ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH4) = N3.frac (248421440476571130621576792661005826131987634100) (166211247093552238495263107238878044879342478719931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166211247093552238495263107238878044879342478719931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163478729654865669466841750672146314155397351039517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166211247093552238495263107238878044879342478719931 + (248421440476571130621576792661005826131987634100 : Int) * 7) * (1163478729654865669466841750672146314155397351039517 : Int) = (167950197176888236409614144787505085662266392158631 : Int) * 7 * 166211247093552238495263107238878044879342478719931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH4)) = N3.frac (167950197176888236409614144787505085662266392158631) (1163478729654865669466841750672146314155397351039517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163478729654865669466841750672146314155397351039517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163478729654865669466841750672146314155397351039517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167950197176888236409614144787505085662266392158631 : Int) * 1163478729654865669466841750672146314155397351039517 = (167950197176888236409614144787505085662266392158631 : Int) * 1163478729654865669466841750672146314155397351039517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH4)) = q11EdgeS000G018082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 3 2 q11EdgeS000G018082P03LogH4 q11EdgeS000G018082P03LogH3 q11EdgeS000G018082P03LogH4_exact hBridge32
theorem q11EdgeS000G018082P03LogH2_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 2 4 = q11EdgeS000G018082P03LogH2 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH2 = N3.frac (652297045988472596647651639152368151842898205104918285695673741059503815584) (3230459300152135394719024667078112095436281553900035587193855989284932967295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P03LogH3 = N3.frac (167950197176888236409614144787505085662266392158631) (1163478729654865669466841750672146314155397351039517) := rfl
  have hInt19 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163478729654865669466841750672146314155397351039517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646091860030427078943804933415622419087256310780007117438771197856986593459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51725216685004200549225 : Int) * (167950197176888236409614144787505085662266392158631 : Int) * (646091860030427078943804933415622419087256310780007117438771197856986593459 : Int) = (1241037191609103540769341147349146551128378864982233651380508640503444425 : Int) * 3887172927995500509731689 * 1163478729654865669466841750672146314155397351039517 := rfl
  have hBridge23 : ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH3) = N3.frac (1241037191609103540769341147349146551128378864982233651380508640503444425) (646091860030427078943804933415622419087256310780007117438771197856986593459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646091860030427078943804933415622419087256310780007117438771197856986593459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3230459300152135394719024667078112095436281553900035587193855989284932967295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 646091860030427078943804933415622419087256310780007117438771197856986593459 + (1241037191609103540769341147349146551128378864982233651380508640503444425 : Int) * 5) * (3230459300152135394719024667078112095436281553900035587193855989284932967295 : Int) = (652297045988472596647651639152368151842898205104918285695673741059503815584 : Int) * 5 * 646091860030427078943804933415622419087256310780007117438771197856986593459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH3)) = N3.frac (652297045988472596647651639152368151842898205104918285695673741059503815584) (3230459300152135394719024667078112095436281553900035587193855989284932967295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3230459300152135394719024667078112095436281553900035587193855989284932967295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3230459300152135394719024667078112095436281553900035587193855989284932967295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (652297045988472596647651639152368151842898205104918285695673741059503815584 : Int) * 3230459300152135394719024667078112095436281553900035587193855989284932967295 = (652297045988472596647651639152368151842898205104918285695673741059503815584 : Int) * 3230459300152135394719024667078112095436281553900035587193855989284932967295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH3)) = q11EdgeS000G018082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 2 3 q11EdgeS000G018082P03LogH3 q11EdgeS000G018082P03LogH2 q11EdgeS000G018082P03LogH3_exact hBridge32
theorem q11EdgeS000G018082P03LogH1_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 1 5 = q11EdgeS000G018082P03LogH1 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH1 = N3.frac (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691) (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P03LogH2 = N3.frac (652297045988472596647651639152368151842898205104918285695673741059503815584) (3230459300152135394719024667078112095436281553900035587193855989284932967295) := rfl
  have hInt19 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3230459300152135394719024667078112095436281553900035587193855989284932967295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2511470787308534313511835511091989258907507696653060244769795735669270835448607006476391234212422251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51725216685004200549225 : Int) * (652297045988472596647651639152368151842898205104918285695673741059503815584 : Int) * (2511470787308534313511835511091989258907507696653060244769795735669270835448607006476391234212422251 : Int) = (6748041209348379015927076459895290883131560639429321971040933515783216726117108033694287182824480 : Int) * 3887172927995500509731689 * 3230459300152135394719024667078112095436281553900035587193855989284932967295 := rfl
  have hBridge23 : ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH2) = N3.frac (6748041209348379015927076459895290883131560639429321971040933515783216726117108033694287182824480) (2511470787308534313511835511091989258907507696653060244769795735669270835448607006476391234212422251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2511470787308534313511835511091989258907507696653060244769795735669270835448607006476391234212422251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2511470787308534313511835511091989258907507696653060244769795735669270835448607006476391234212422251 + (6748041209348379015927076459895290883131560639429321971040933515783216726117108033694287182824480 : Int) * 3) * (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 : Int) = (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691 : Int) * 3 * 2511470787308534313511835511091989258907507696653060244769795735669270835448607006476391234212422251 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH2)) = N3.frac (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691) (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691 : Int) * 7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 = (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691 : Int) * 7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH2)) = q11EdgeS000G018082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 1 4 q11EdgeS000G018082P03LogH2 q11EdgeS000G018082P03LogH1 q11EdgeS000G018082P03LogH2_exact hBridge32
theorem q11EdgeS000G018082P03LogH0_exact : hsum (q11EdgeS000G018082P03LogY ^ 2) 0 6 = q11EdgeS000G018082P03LogH0 := by
  have hBridge1 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt2 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge6 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge8 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P03LogH0 = N3.frac (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764) (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P03LogH1 = N3.frac (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691) (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753) := rfl
  have hInt19 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51725216685004200549225 : Int) * (2531714910936579450559616740471675131556902378571348210682918536216620485626958330577474095760895691 : Int) * (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) = (43651167450950227655340492001428668136207380753367733349830233882447101329214130195399576075553794689757736780393378629825 : Int) * 3887172927995500509731689 * 7534412361925602940535506533275967776722523089959180734309387207007812506345821019429173702637266753 := rfl
  have hBridge23 : ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH1) = N3.frac (43651167450950227655340492001428668136207380753367733349830233882447101329214130195399576075553794689757736780393378629825) (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 + (43651167450950227655340492001428668136207380753367733349830233882447101329214130195399576075553794689757736780393378629825 : Int) * 1) * (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) = (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764 : Int) * 1 * 9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH1)) = N3.frac (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764) (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764 : Int) * 9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 = (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764 : Int) * 9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P03LogY ^ 2) * q11EdgeS000G018082P03LogH1)) = q11EdgeS000G018082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 0 5 q11EdgeS000G018082P03LogH1 q11EdgeS000G018082P03LogH0 q11EdgeS000G018082P03LogH1_exact hBridge32
theorem q11EdgeS000G018082P03LogP0_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P03LogP0 := by
  have hBridge1 : q11EdgeS000G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P03LogP1_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P03LogP1 := by
  have hBridge1 : q11EdgeS000G018082P03LogP1 = N3.frac (51725216685004200549225) (3887172927995500509731689) := rfl
  have hBridge2 : q11EdgeS000G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt4 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge8 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge10 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51725216685004200549225 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1 * 3887172927995500509731689 := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogP0 * (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51725216685004200549225 : Int) * 3887172927995500509731689 = (51725216685004200549225 : Int) * 3887172927995500509731689 := rfl
  have hBridge19 : (q11EdgeS000G018082P03LogP0 * (q11EdgeS000G018082P03LogY ^ 2)) = q11EdgeS000G018082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 0 q11EdgeS000G018082P03LogP0 q11EdgeS000G018082P03LogP1 q11EdgeS000G018082P03LogP0_exact hBridge19
theorem q11EdgeS000G018082P03LogP2_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P03LogP2 := by
  have hBridge1 : q11EdgeS000G018082P03LogP2 = N3.frac (2675498041110636937862718285282863791648100625) (15110113372141112590478464294443458625394770792721) := rfl
  have hBridge2 : q11EdgeS000G018082P03LogP1 = N3.frac (51725216685004200549225) (3887172927995500509731689) := rfl
  have hBridge3 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt4 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge8 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge10 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge9.trans hBridge8
  have hInt11 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15110113372141112590478464294443458625394770792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51725216685004200549225 : Int) * (51725216685004200549225 : Int) * (15110113372141112590478464294443458625394770792721 : Int) = (2675498041110636937862718285282863791648100625 : Int) * 3887172927995500509731689 * 3887172927995500509731689 := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogP1 * (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (2675498041110636937862718285282863791648100625) (15110113372141112590478464294443458625394770792721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15110113372141112590478464294443458625394770792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15110113372141112590478464294443458625394770792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2675498041110636937862718285282863791648100625 : Int) * 15110113372141112590478464294443458625394770792721 = (2675498041110636937862718285282863791648100625 : Int) * 15110113372141112590478464294443458625394770792721 := rfl
  have hBridge19 : (q11EdgeS000G018082P03LogP1 * (q11EdgeS000G018082P03LogY ^ 2)) = q11EdgeS000G018082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 1 q11EdgeS000G018082P03LogP1 q11EdgeS000G018082P03LogP2 q11EdgeS000G018082P03LogP1_exact hBridge19
theorem q11EdgeS000G018082P03LogP3_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P03LogP3 := by
  have hBridge1 : q11EdgeS000G018082P03LogP3 = N3.frac (138390715916751972230537060393496371754788336359214716115553065765625) (58735623639129734449436812128692947189750573707273374312615563441544235769) := rfl
  have hBridge2 : q11EdgeS000G018082P03LogP2 = N3.frac (2675498041110636937862718285282863791648100625) (15110113372141112590478464294443458625394770792721) := rfl
  have hBridge3 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt4 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge8 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge10 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge9.trans hBridge8
  have hInt11 : (15110113372141112590478464294443458625394770792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58735623639129734449436812128692947189750573707273374312615563441544235769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2675498041110636937862718285282863791648100625 : Int) * (51725216685004200549225 : Int) * (58735623639129734449436812128692947189750573707273374312615563441544235769 : Int) = (138390715916751972230537060393496371754788336359214716115553065765625 : Int) * 15110113372141112590478464294443458625394770792721 * 3887172927995500509731689 := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogP2 * (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (138390715916751972230537060393496371754788336359214716115553065765625) (58735623639129734449436812128692947189750573707273374312615563441544235769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58735623639129734449436812128692947189750573707273374312615563441544235769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58735623639129734449436812128692947189750573707273374312615563441544235769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138390715916751972230537060393496371754788336359214716115553065765625 : Int) * 58735623639129734449436812128692947189750573707273374312615563441544235769 = (138390715916751972230537060393496371754788336359214716115553065765625 : Int) * 58735623639129734449436812128692947189750573707273374312615563441544235769 := rfl
  have hBridge19 : (q11EdgeS000G018082P03LogP2 * (q11EdgeS000G018082P03LogY ^ 2)) = q11EdgeS000G018082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 2 q11EdgeS000G018082P03LogP2 q11EdgeS000G018082P03LogP3 q11EdgeS000G018082P03LogP2_exact hBridge19
theorem q11EdgeS000G018082P03LogP4_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P03LogP4 := by
  have hBridge1 : q11EdgeS000G018082P03LogP4 = N3.frac (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625) (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841) := rfl
  have hBridge2 : q11EdgeS000G018082P03LogP3 = N3.frac (138390715916751972230537060393496371754788336359214716115553065765625) (58735623639129734449436812128692947189750573707273374312615563441544235769) := rfl
  have hBridge3 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt4 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge8 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge10 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge9.trans hBridge8
  have hInt11 : (58735623639129734449436812128692947189750573707273374312615563441544235769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138390715916751972230537060393496371754788336359214716115553065765625 : Int) * (51725216685004200549225 : Int) * (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 : Int) = (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625 : Int) * 58735623639129734449436812128692947189750573707273374312615563441544235769 * 3887172927995500509731689 := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogP3 * (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625) (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625 : Int) * 228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 = (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625 : Int) * 228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 := rfl
  have hBridge19 : (q11EdgeS000G018082P03LogP3 * (q11EdgeS000G018082P03LogY ^ 2)) = q11EdgeS000G018082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 3 q11EdgeS000G018082P03LogP3 q11EdgeS000G018082P03LogP4 q11EdgeS000G018082P03LogP3_exact hBridge19
theorem q11EdgeS000G018082P03LogP5_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P03LogP5 := by
  have hBridge1 : q11EdgeS000G018082P03LogP5 = N3.frac (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625) (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449) := rfl
  have hBridge2 : q11EdgeS000G018082P03LogP4 = N3.frac (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625) (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841) := rfl
  have hBridge3 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt4 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge8 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge10 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge9.trans hBridge8
  have hInt11 : (228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7158289767986855502040123530438001397748110063870460075554076564040396330893973170125390625 : Int) * (51725216685004200549225 : Int) * (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 : Int) = (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625 : Int) * 228315526118957664864712319190180841718864336059369113160890521424479166858964273316035566746583841 * 3887172927995500509731689 := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogP4 * (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625) (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625 : Int) * 887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 = (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625 : Int) * 887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 := rfl
  have hBridge19 : (q11EdgeS000G018082P03LogP4 * (q11EdgeS000G018082P03LogY ^ 2)) = q11EdgeS000G018082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 4 q11EdgeS000G018082P03LogP4 q11EdgeS000G018082P03LogP5 q11EdgeS000G018082P03LogP4_exact hBridge19
theorem q11EdgeS000G018082P03LogP6_exact : (q11EdgeS000G018082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P03LogP6 := by
  have hBridge1 : q11EdgeS000G018082P03LogP6 = N3.frac (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625) (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361) := rfl
  have hBridge2 : q11EdgeS000G018082P03LogP5 = N3.frac (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625) (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449) := rfl
  have hBridge3 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hInt4 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge8 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge10 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge9.trans hBridge8
  have hInt11 : (887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370264089343168545823347091791762096883668549713610596919150087471640541426526392534988628220949519127742666015625 : Int) * (51725216685004200549225 : Int) * (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 : Int) = (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625 : Int) * 887501932170661838952329953712180076903233580164931592724496163649637732500604790892872572445219411207537042523916253037449 * 3887172927995500509731689 := rfl
  have hBridge15 : (q11EdgeS000G018082P03LogP5 * (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625) (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625 : Int) * 3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 = (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625 : Int) * 3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 := rfl
  have hBridge19 : (q11EdgeS000G018082P03LogP5 * (q11EdgeS000G018082P03LogY ^ 2)) = q11EdgeS000G018082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03LogY ^ 2) 5 q11EdgeS000G018082P03LogP5 q11EdgeS000G018082P03LogP6 q11EdgeS000G018082P03LogP5_exact hBridge19
def q11EdgeS000G018082P03LogPositive : QI := ⟨((634722751167 : Rat) / 549755813888), ((1269445502339 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P03LogPositive_exact : logPos q11EdgeS000G018082P03LogArgument q11EdgeS000G018082P03LogK = q11EdgeS000G018082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P03LogArgument q11EdgeS000G018082P03LogK q11EdgeS000G018082P03LogDown q11EdgeS000G018082P03LogUp q11EdgeS000G018082P03LogY q11EdgeS000G018082P03LogH0 q11EdgeS000G018082P03LogP6 q11EdgeS000G018082P03LogPositive
    q11EdgeS000G018082P03LogDown_exact q11EdgeS000G018082P03LogUp_exact q11EdgeS000G018082P03LogY_exact q11EdgeS000G018082P03LogH0_exact q11EdgeS000G018082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03LogDown = N3.frac (872079843091) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082P03LogUp = N3.frac (218019960773) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G018082P03LogY = N3.frac (-227431784685) (1971591470867) := rfl
  have hBridge7 : q11EdgeS000G018082P03LogH0 = N3.frac (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764) (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939) := rfl
  have hBridge8 : q11EdgeS000G018082P03LogP6 = N3.frac (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625) (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872079843091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872079843090 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971591470867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971591470866 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227431784685 : Int) * 1 < (0 : Int) * 1971591470867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227431784684 rfl
  have hBridge16 : q11EdgeS000G018082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082P03LogY) = N3.frac (227431784685) (1971591470867) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227431784685) (1971591470867))
  have hInt18 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227431784685 : Int) * (9806172421328230456130969982835409514071776762567615253319288034028462158835866830016997872972967317972665204543472162041764 : Int) * (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) = (-2230235294711507210810838103296421002398172810299664240046834047712658158870029135139759355136090883886701123515322444479773900025584340 : Int) * 1971591470867 * 9762521253877280228475629490833980845935569381814247519969457800146015057506652699821598296897413523282907467763078783411939 := rfl
  have hBridge22 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0) = N3.frac (-2230235294711507210810838103296421002398172810299664240046834047712658158870029135139759355136090883886701123515322444479773900025584340) (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2230235294711507210810838103296421002398172810299664240046834047712658158870029135139759355136090883886701123515322444479773900025584340 : Int) * (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) = (-4460470589423014421621676206592842004796345620599328480093668095425316317740058270279518710272181767773402247030644888959547800051168680 : Int) * 1 * 19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) = N3.frac (-4460470589423014421621676206592842004796345620599328480093668095425316317740058270279518710272181767773402247030644888959547800051168680) (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6801741137171729886627611496177949182122823360912312827459667196167803445127761578848639625386070569639185567784498757544134039871337486443146100603729962189987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227431784685 : Int) * (19151990251951147669722515832287681996891050861793651888196888081472151321005384342629421014572124825596698917209124882834856367431640625 : Int) * (6801741137171729886627611496177949182122823360912312827459667196167803445127761578848639625386070569639185567784498757544134039871337486443146100603729962189987 : Int) = (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * 1971591470867 * 3449873484277495669911283776433089431024640629132945783134983436598948566964774488139868115867231315005788708182268585058398115622658034830259021361 := rfl
  have hBridge32 : ((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) = N3.frac (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125) (6801741137171729886627611496177949182122823360912312827459667196167803445127761578848639625386070569639185567784498757544134039871337486443146100603729962189987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971591470867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227431784685 : Int) * (-227431784685 : Int) * (3887172927995500509731689 : Int) = (51725216685004200549225 : Int) * 1971591470867 * 1971591470867 := rfl
  have hBridge37 : (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) = N3.frac (51725216685004200549225) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082P03LogY ^ 2) = (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogY) := pow_two q11EdgeS000G018082P03LogY
  have hBridge39 : (q11EdgeS000G018082P03LogY ^ 2) = N3.frac (51725216685004200549225) (3887172927995500509731689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887172927995500509731689 - (51725216685004200549225 : Int) * 1) * (3887172927995500509731689 : Int) = (3835447711310496309182464 : Int) * 1 * 3887172927995500509731689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2)) = N3.frac (3835447711310496309182464) (3887172927995500509731689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6801741137171729886627611496177949182122823360912312827459667196167803445127761578848639625386070569639185567784498757544134039871337486443146100603729962189987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887172927995500509731689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6711232806137190985649430711698005629831786268239711118951048540248772960551578686059149695417898252038322635511410227670916993903410773616658123725533517709312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3835447711310496309182464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * 3887172927995500509731689 * (6711232806137190985649430711698005629831786268239711118951048540248772960551578686059149695417898252038322635511410227670916993903410773616658123725533517709312 : Int) = (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * 6801741137171729886627611496177949182122823360912312827459667196167803445127761578848639625386070569639185567784498757544134039871337486443146100603729962189987 * (3835447711310496309182464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))) = N3.frac (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125) (6711232806137190985649430711698005629831786268239711118951048540248772960551578686059149695417898252038322635511410227670916993903410773616658123725533517709312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6711232806137190985649430711698005629831786268239711118951048540248772960551578686059149695417898252038322635511410227670916993903410773616658123725533517709312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * (3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 : Int) = (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * 1 * 6711232806137190985649430711698005629831786268239711118951048540248772960551578686059149695417898252038322635511410227670916993903410773616658123725533517709312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2)))) = N3.frac (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125) (3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G018082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G018082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((218019960773 : Int) * 1099511627776 - (872079843091 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G018082P03LogUp - q11EdgeS000G018082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872079843091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872079843091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872079843091 : Int) = (1 : Int) * 1099511627776 * (872079843091 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082P03LogUp - q11EdgeS000G018082P03LogDown) / q11EdgeS000G018082P03LogDown) = N3.frac (1) (872079843091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4460470589423014421621676206592842004796345620599328480093668095425316317740058270279518710272181767773402247030644888959547800051168680 : Int) * 3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 - (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * 19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113) * (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) = (-8553950856833054049236792014375278745983004545972716840788998528049228037783099959092510783015898561339588269787010270834677410053769215875958903540363568123135 : Int) * 19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 * 3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) = N3.frac (-8553950856833054049236792014375278745983004545972716840788998528049228037783099959092510783015898561339588269787010270834677410053769215875958903540363568123135) (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8553950856833054049236792014375278745983004545972716840788998528049228037783099959092510783015898561339588269787010270834677410053769215875958903540363568123135 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216) * (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 : Int) = (20321198567093081214930000986742913036082912618917845988476976723450661678198479198767923771483406624351639731754566367886230529454246139915062523592600015265682828841379511797 : Int) * 36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogK : Rat) * L2.lo)) = N3.frac (20321198567093081214930000986742913036082912618917845988476976723450661678198479198767923771483406624351639731754566367886230529454246139915062523592600015265682828841379511797) (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4460470589423014421621676206592842004796345620599328480093668095425316317740058270279518710272181767773402247030644888959547800051168680 : Int) * 3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 + (4355771323270972317958970714465355662894676319002837529136238343032417057062634889538564746932381740738051604785478331470172905770614137081298828125 : Int) * 19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113) * (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) = (-8553950856737227080124830623380181390264766721389033961770936102408230794236386783837132815446050136907075871490773135529396886761425411949005392524574993904385 : Int) * 19247703638302256052373804165097090590543014156204282188873390259106367954598270986079001614674793690977284284927266884863545733778481113 * 3355616403068595492824715355849002814915893134119855559475524270124386480275789343029574847708949126019161317755705113835458496951705386808329061862766758854656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) = N3.frac (-8553950856737227080124830623380181390264766721389033961770936102408230794236386783837132815446050136907075871490773135529396886761425411949005392524574993904385) (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872079843091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8553950856737227080124830623380181390264766721389033961770936102408230794236386783837132815446050136907075871490773135529396886761425411949005392524574993904385 : Int) * 872079843091 + (1 : Int) * 36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216) * (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) = (-8553950856694900932208231121193704051611992019948454596557668939530091143037663293763357718253932385504907842010686317592676319972739216058225796293463989515009 : Int) * 36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 * 872079843091 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogUp - q11EdgeS000G018082P03LogDown) / q11EdgeS000G018082P03LogDown)) = N3.frac (-8553950856694900932208231121193704051611992019948454596557668939530091143037663293763357718253932385504907842010686317592676319972739216058225796293463989515009) (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8553950856694900932208231121193704051611992019948454596557668939530091143037663293763357718253932385504907842010686317592676319972739216058225796293463989515009 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216) * (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 : Int) = (20321198567158957754686005536746481587724928201886052540104841197494399908452603935206622333785058360316095848633991814403422721089213711327202985600044920126136071792286679563 : Int) * 36911780433754550421071868914339030964074824475318411154230766971368251283033682773325323324798440386210774495312756252190043466468759254891619680490434347401216 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogUp - q11EdgeS000G018082P03LogDown) / q11EdgeS000G018082P03LogDown)) + ((q11EdgeS000G018082P03LogK : Rat) * L2.hi)) = N3.frac (20321198567158957754686005536746481587724928201886052540104841197494399908452603935206622333785058360316095848633991814403422721089213711327202985600044920126136071792286679563) (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269445502334 : Int) * 17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 ≤ (20321198567093081214930000986742913036082912618917845988476976723450661678198479198767923771483406624351639731754566367886230529454246139915062523592600015265682828841379511797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2412001590021621532578773972986048569209138295331516505604104449520352513387860604626984813433695377391007507491607179454688008742018993391492227878499579517587121295664873472 rfl
  have hInt115 : (20321198567093081214930000986742913036082912618917845988476976723450661678198479198767923771483406624351639731754566367886230529454246139915062523592600015265682828841379511797 : Int) * 1099511627776 < ((1269445502334 : Int)+1) * 17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15188906896227610960379232368156143777399416771405854535803846414970276340902950349145237383526010159551843795281275402346747207431515044623692022233287428482412878704335126527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogK : Rat) * L2.lo))) = N3.frac (1269445502334) 1099511627776 := root129_rdn_cert (1269445502334 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269445502339 : Int)-1) * 17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 < (20321198567158957754686005536746481587724928201886052540104841197494399908452603935206622333785058360316095848633991814403422721089213711327202985600044920126136071792286679563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4440389104399632205232793433132550445705285264123082794525023558312016196085054264818145369330179578236784520153693445849072388383965191489187201185750833607524807556242341887 rfl
  have hInt119 : (20321198567158957754686005536746481587724928201886052540104841197494399908452603935206622333785058360316095848633991814403422721089213711327202985600044920126136071792286679563 : Int) * 1099511627776 ≤ (1269445502339 : Int) * 17600908486249232492958006341142192346608555066737371041407950864490628854290810953772222196959705536942851302772882581801435216173534038015184250111787008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13160519381849600287725212908009641900903269802614288246882927306178612658205756688954076827629525958706066782619189135952362827789568846525997048926036174392475192443757658112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogUp - q11EdgeS000G018082P03LogDown) / q11EdgeS000G018082P03LogDown)) + ((q11EdgeS000G018082P03LogK : Rat) * L2.hi))) = N3.frac (1269445502339) 1099511627776 := root129_rup_cert (1269445502339 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082P03LogPositive.lo = N3.frac (634722751167) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G018082P03LogPositive.hi = N3.frac (1269445502339) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269445502334 : Int) * 549755813888 = (634722751167 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogK : Rat) * L2.lo))) = q11EdgeS000G018082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269445502339 : Int) * 1099511627776 = (1269445502339 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082P03LogY * q11EdgeS000G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P03LogY) * q11EdgeS000G018082P03LogP6) / ((1 : Rat) - (q11EdgeS000G018082P03LogY ^ 2))))) + ((q11EdgeS000G018082P03LogUp - q11EdgeS000G018082P03LogDown) / q11EdgeS000G018082P03LogDown)) + ((q11EdgeS000G018082P03LogK : Rat) * L2.hi))) = q11EdgeS000G018082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082P03LogValue : QI := ⟨((634722751167 : Rat) / 549755813888), ((1269445502339 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P03LogValue_exact : logI q11EdgeS000G018082P03LogArgument = q11EdgeS000G018082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P03LogArgument q11EdgeS000G018082P03LogK q11EdgeS000G018082P03LogPositive q11EdgeS000G018082P03LogValue q11EdgeS000G018082P03LogK_exact q11EdgeS000G018082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03LogArgument = N3.frac (12695543253448363253069137374286094401) (4001611073426293263765643245376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4001611073426293263765643245376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4001611073426293263765643245376562499 rfl
  have hInt7 : (0 : Int) * 4001611073426293263765643245376562500 < (12695543253448363253069137374286094401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12695543253448363253069137374286094400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P03LogPositive.lo = N3.frac (634722751167) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G018082P03LogPositive.hi = N3.frac (1269445502339) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082P03LogValue.lo = N3.frac (634722751167) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G018082P03LogValue.hi = N3.frac (1269445502339) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634722751167 : Int) * 549755813888 = (634722751167 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G018082P03LogPositive.lo = q11EdgeS000G018082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269445502339 : Int) * 1099511627776 = (1269445502339 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082P03LogPositive.hi = q11EdgeS000G018082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P03AtanMagnitude : Rat := ((3562487805402345951 : Rat) / 64991459500000000)
def q11EdgeS000G018082P03AtanReduced : Rat := ((64991459500000000 : Rat) / 3562487805402345951)
def q11EdgeS000G018082P03AtanRatio : Rat := ((64991459500000000 : Rat) / 3562487805402345951)
def q11EdgeS000G018082P03AtanDown : Rat := ((20058697553 : Rat) / 1099511627776)
def q11EdgeS000G018082P03AtanUp : Rat := ((10029348777 : Rat) / 549755813888)
def q11EdgeS000G018082P03AtanIndex : Nat := 0
theorem q11EdgeS000G018082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P03AtanArgument = q11EdgeS000G018082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P03AtanArgument = N3.frac (3562487805402345951) (64991459500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64991459500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64991459499999999 rfl
  have hInt5 : (0 : Int) * 64991459500000000 ≤ (3562487805402345951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3562487805402345951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P03AtanMagnitude = N3.frac (3562487805402345951) (64991459500000000) := rfl
  have hInt8 : (64991459500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64991459500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3562487805402345951 : Int) * 64991459500000000 = (3562487805402345951 : Int) * 64991459500000000 := rfl
  have hBridge11 : q11EdgeS000G018082P03AtanArgument = q11EdgeS000G018082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P03AtanMagnitude = q11EdgeS000G018082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P03AtanMagnitude = N3.frac (3562487805402345951) (64991459500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64991459500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64991459499999999 rfl
  have hInt5 : (1 : Int) * 64991459500000000 < (3562487805402345951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497496345902345950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (64991459500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 64991459500000000 * (3562487805402345951 : Int) = (64991459500000000 : Int) * 1 * (3562487805402345951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P03AtanMagnitude) = N3.frac (64991459500000000) (3562487805402345951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P03AtanReduced = N3.frac (64991459500000000) (3562487805402345951) := rfl
  have hInt14 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (64991459500000000 : Int) * 3562487805402345951 = (64991459500000000 : Int) * 3562487805402345951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P03AtanMagnitude) = q11EdgeS000G018082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P03AtanIndex_exact : atIdx q11EdgeS000G018082P03AtanReduced = q11EdgeS000G018082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P03AtanReduced = N3.frac (64991459500000000) (3562487805402345951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3562487805402345951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3562487805402345950 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (64991459500000000 : Int) * 8 < (1 : Int) * 3562487805402345951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3042556129402345950 rfl
  have hBridge13 : q11EdgeS000G018082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P03AtanIndex]
theorem q11EdgeS000G018082P03AtanRatio_exact : (q11EdgeS000G018082P03AtanReduced - (q11EdgeS000G018082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P03AtanReduced * ((q11EdgeS000G018082P03AtanIndex : Rat) / 4)) = q11EdgeS000G018082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P03AtanReduced = N3.frac (64991459500000000) (3562487805402345951) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((64991459500000000 : Int) * 1 - (0 : Int) * 3562487805402345951) * (3562487805402345951 : Int) = (64991459500000000 : Int) * 3562487805402345951 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P03AtanReduced - ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (64991459500000000) (3562487805402345951) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64991459500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3562487805402345951 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P03AtanReduced * ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P03AtanReduced * ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (64991459500000000 : Int) * 1 * (3562487805402345951 : Int) = (64991459500000000 : Int) * 3562487805402345951 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P03AtanReduced - ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P03AtanReduced * ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64991459500000000) (3562487805402345951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P03AtanRatio = N3.frac (64991459500000000) (3562487805402345951) := rfl
  have hInt35 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3562487805402345951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (64991459500000000 : Int) * 3562487805402345951 = (64991459500000000 : Int) * 3562487805402345951 := rfl
  have hBridge38 : ((q11EdgeS000G018082P03AtanReduced - ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P03AtanReduced * ((q11EdgeS000G018082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P03AtanDown_exact : rdn q11EdgeS000G018082P03AtanRatio = q11EdgeS000G018082P03AtanDown := by
  have hBridge1 : q11EdgeS000G018082P03AtanRatio = N3.frac (64991459500000000) (3562487805402345951) := rfl
  have hInt2 : 0 < (3562487805402345951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20058697553 : Int) * 3562487805402345951 ≤ (64991459500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566602164216842097 rfl
  have hInt4 : (64991459500000000 : Int) * 1099511627776 < ((20058697553 : Int)+1) * 3562487805402345951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995885641185503853 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P03AtanRatio) = N3.frac (20058697553) 1099511627776 := root129_rdn_cert (20058697553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20058697553 : Int) * 1099511627776 = (20058697553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P03AtanRatio) = q11EdgeS000G018082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P03AtanUp_exact : rup q11EdgeS000G018082P03AtanRatio = q11EdgeS000G018082P03AtanUp := by
  have hBridge1 : q11EdgeS000G018082P03AtanRatio = N3.frac (64991459500000000) (3562487805402345951) := rfl
  have hInt2 : 0 < (3562487805402345951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20058697554 : Int)-1) * 3562487805402345951 < (64991459500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566602164216842096 rfl
  have hInt4 : (64991459500000000 : Int) * 1099511627776 ≤ (20058697554 : Int) * 3562487805402345951 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995885641185503854 rfl
  have hBridge5 : (rup q11EdgeS000G018082P03AtanRatio) = N3.frac (20058697554) 1099511627776 := root129_rup_cert (20058697554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P03AtanUp = N3.frac (10029348777) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20058697554 : Int) * 549755813888 = (10029348777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P03AtanRatio) = q11EdgeS000G018082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P03AtanH0 : Rat := ((8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G018082P03AtanH1 : Rat := ((2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G018082P03AtanH2 : Rat := ((1224134012828001342091905918552122276862589917846050463692155531751685432613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G018082P03AtanH3 : Rat := ((144651218498807194383779981220557487345731367599359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G018082P03AtanH4 : Rat := ((13294562853633216368077655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G018082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P03AtanP1 : Rat := ((402351347522728187809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G018082P03AtanP2 : Rat := ((161886606853355190232885015776081176220481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G018082P03AtanP3 : Rat := ((65135294413329584890644928195462952608156188311316216960316129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G018082P03AtanP4 : Rat := ((26207273478492787646787290281895849023380083306101669625730714068195283579923871361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G018082P03AtanP5 : Rat := ((10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G018082P03AtanP6 : Rat := ((4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G018082P03AtanH6_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 6 0 = q11EdgeS000G018082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P03AtanH5_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 5 1 = q11EdgeS000G018082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-402351347522728187809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH6)) = q11EdgeS000G018082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P03AtanDown ^ 2) 5 0 q11EdgeS000G018082P03AtanH6 q11EdgeS000G018082P03AtanH5 q11EdgeS000G018082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f2b187933072162e : q11EdgeS000G018082P03AtanH4 = N3.frac (13294562853633216368077655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanH4_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 4 2 = q11EdgeS000G018082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH4 = N3.frac (13294562853633216368077655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2b187933072162e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-402351347522728187809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-402351347522728187809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH5) = N3.frac (-402351347522728187809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-402351347522728187809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294562853633216368077655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH5)) = N3.frac (13294562853633216368077655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294562853633216368077655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294562853633216368077655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH5)) = q11EdgeS000G018082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P03AtanDown ^ 2) 4 1 q11EdgeS000G018082P03AtanH5 q11EdgeS000G018082P03AtanH4 q11EdgeS000G018082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c02a4bd06114231c : q11EdgeS000G018082P03AtanH3 = N3.frac (144651218498807194383779981220557487345731367599359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanH3_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 3 3 = q11EdgeS000G018082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH3 = N3.frac (144651218498807194383779981220557487345731367599359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c02a4bd06114231c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P03AtanH4 = N3.frac (13294562853633216368077655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2b187933072162e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-402351347522728187809 : Int) * (13294562853633216368077655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5349085278884931197831031193504514315136307895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH4) = N3.frac (-5349085278884931197831031193504514315136307895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5349085278884931197831031193504514315136307895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144651218498807194383779981220557487345731367599359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH4)) = N3.frac (144651218498807194383779981220557487345731367599359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144651218498807194383779981220557487345731367599359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144651218498807194383779981220557487345731367599359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH4)) = q11EdgeS000G018082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P03AtanDown ^ 2) 3 2 q11EdgeS000G018082P03AtanH4 q11EdgeS000G018082P03AtanH3 q11EdgeS000G018082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d899cd3c1751a4a : q11EdgeS000G018082P03AtanH2 = N3.frac (1224134012828001342091905918552122276862589917846050463692155531751685432613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanH2_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 2 4 = q11EdgeS000G018082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH2 = N3.frac (1224134012828001342091905918552122276862589917846050463692155531751685432613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2d899cd3c1751a4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P03AtanH3 = N3.frac (144651218498807194383779981220557487345731367599359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c02a4bd06114231c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-402351347522728187809 : Int) * (144651218498807194383779981220557487345731367599359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-58200612683799661863849892544050921171284537750694857223513148820014431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH3) = N3.frac (-58200612683799661863849892544050921171284537750694857223513148820014431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-58200612683799661863849892544050921171284537750694857223513148820014431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224134012828001342091905918552122276862589917846050463692155531751685432613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH3)) = N3.frac (1224134012828001342091905918552122276862589917846050463692155531751685432613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224134012828001342091905918552122276862589917846050463692155531751685432613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224134012828001342091905918552122276862589917846050463692155531751685432613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH3)) = q11EdgeS000G018082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P03AtanDown ^ 2) 2 3 q11EdgeS000G018082P03AtanH3 q11EdgeS000G018082P03AtanH2 q11EdgeS000G018082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e61ea853ab54502 : q11EdgeS000G018082P03AtanH1 = N3.frac (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanH1_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 1 5 = q11EdgeS000G018082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH1 = N3.frac (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e61ea853ab54502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P03AtanH2 = N3.frac (1224134012828001342091905918552122276862589917846050463692155531751685432613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2d899cd3c1751a4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-402351347522728187809 : Int) * (1224134012828001342091905918552122276862589917846050463692155531751685432613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-492531969609750973469426444889840541736042418249338340558493519067556515693651565282217677614917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH2) = N3.frac (-492531969609750973469426444889840541736042418249338340558493519067556515693651565282217677614917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-492531969609750973469426444889840541736042418249338340558493519067556515693651565282217677614917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH2)) = N3.frac (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH2)) = q11EdgeS000G018082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P03AtanDown ^ 2) 1 4 q11EdgeS000G018082P03AtanH2 q11EdgeS000G018082P03AtanH1 q11EdgeS000G018082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_50890864fa55f79d : q11EdgeS000G018082P03AtanH0 = N3.frac (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanH0_exact : hsum (-q11EdgeS000G018082P03AtanDown ^ 2) 0 6 = q11EdgeS000G018082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge8 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (-402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P03AtanH0 = N3.frac (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_50890864fa55f79d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P03AtanH1 = N3.frac (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e61ea853ab54502
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-402351347522728187809 : Int) * (2466572494519041394192780644180942851824387680903684610948274563515596226760946183711238992734130363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-992428766932233392261686362891979110684919688888958262428056430108209960967262227733634096231050917244659443794553344667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH1) = N3.frac (-992428766932233392261686362891979110684919688888958262428056430108209960967262227733634096231050917244659443794553344667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-992428766932233392261686362891979110684919688888958262428056430108209960967262227733634096231050917244659443794553344667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH1)) = N3.frac (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P03AtanDown ^ 2)) * q11EdgeS000G018082P03AtanH1)) = q11EdgeS000G018082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P03AtanDown ^ 2) 0 5 q11EdgeS000G018082P03AtanH1 q11EdgeS000G018082P03AtanH0 q11EdgeS000G018082P03AtanH1_exact hBridge33
theorem q11EdgeS000G018082P03AtanP0_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9aef625ee06e036 : q11EdgeS000G018082P03AtanP1 = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanP1_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP1 = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9aef625ee06e036
  have hBridge2 : q11EdgeS000G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge10 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (402351347522728187809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03AtanP0 * (q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402351347522728187809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (402351347522728187809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P03AtanP0 * (q11EdgeS000G018082P03AtanDown ^ 2)) = q11EdgeS000G018082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03AtanDown ^ 2) 0 q11EdgeS000G018082P03AtanP0 q11EdgeS000G018082P03AtanP1 q11EdgeS000G018082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5badc19183c932c2 : q11EdgeS000G018082P03AtanP2 = N3.frac (161886606853355190232885015776081176220481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanP2_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP2 = N3.frac (161886606853355190232885015776081176220481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5badc19183c932c2
  have hBridge2 : q11EdgeS000G018082P03AtanP1 = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9aef625ee06e036
  have hBridge3 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge10 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402351347522728187809 : Int) * (402351347522728187809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (161886606853355190232885015776081176220481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03AtanP1 * (q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (161886606853355190232885015776081176220481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161886606853355190232885015776081176220481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (161886606853355190232885015776081176220481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P03AtanP1 * (q11EdgeS000G018082P03AtanDown ^ 2)) = q11EdgeS000G018082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03AtanDown ^ 2) 1 q11EdgeS000G018082P03AtanP1 q11EdgeS000G018082P03AtanP2 q11EdgeS000G018082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47448bdee3916bb9 : q11EdgeS000G018082P03AtanP3 = N3.frac (65135294413329584890644928195462952608156188311316216960316129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanP3_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP3 = N3.frac (65135294413329584890644928195462952608156188311316216960316129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47448bdee3916bb9
  have hBridge2 : q11EdgeS000G018082P03AtanP2 = N3.frac (161886606853355190232885015776081176220481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5badc19183c932c2
  have hBridge3 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge10 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161886606853355190232885015776081176220481 : Int) * (402351347522728187809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (65135294413329584890644928195462952608156188311316216960316129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03AtanP2 * (q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (65135294413329584890644928195462952608156188311316216960316129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65135294413329584890644928195462952608156188311316216960316129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (65135294413329584890644928195462952608156188311316216960316129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P03AtanP2 * (q11EdgeS000G018082P03AtanDown ^ 2)) = q11EdgeS000G018082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03AtanDown ^ 2) 2 q11EdgeS000G018082P03AtanP2 q11EdgeS000G018082P03AtanP3 q11EdgeS000G018082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03904d8dd8e29c2c : q11EdgeS000G018082P03AtanP4 = N3.frac (26207273478492787646787290281895849023380083306101669625730714068195283579923871361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanP4_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP4 = N3.frac (26207273478492787646787290281895849023380083306101669625730714068195283579923871361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03904d8dd8e29c2c
  have hBridge2 : q11EdgeS000G018082P03AtanP3 = N3.frac (65135294413329584890644928195462952608156188311316216960316129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47448bdee3916bb9
  have hBridge3 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge10 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65135294413329584890644928195462952608156188311316216960316129 : Int) * (402351347522728187809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26207273478492787646787290281895849023380083306101669625730714068195283579923871361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03AtanP3 * (q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (26207273478492787646787290281895849023380083306101669625730714068195283579923871361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26207273478492787646787290281895849023380083306101669625730714068195283579923871361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26207273478492787646787290281895849023380083306101669625730714068195283579923871361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P03AtanP3 * (q11EdgeS000G018082P03AtanDown ^ 2)) = q11EdgeS000G018082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03AtanDown ^ 2) 3 q11EdgeS000G018082P03AtanP3 q11EdgeS000G018082P03AtanP4 q11EdgeS000G018082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_789ee89425b19f2d : q11EdgeS000G018082P03AtanP5 = N3.frac (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanP5_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP5 = N3.frac (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_789ee89425b19f2d
  have hBridge2 : q11EdgeS000G018082P03AtanP4 = N3.frac (26207273478492787646787290281895849023380083306101669625730714068195283579923871361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03904d8dd8e29c2c
  have hBridge3 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge10 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26207273478492787646787290281895849023380083306101669625730714068195283579923871361 : Int) * (402351347522728187809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03AtanP4 * (q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P03AtanP4 * (q11EdgeS000G018082P03AtanDown ^ 2)) = q11EdgeS000G018082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03AtanDown ^ 2) 4 q11EdgeS000G018082P03AtanP4 q11EdgeS000G018082P03AtanP5 q11EdgeS000G018082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa72646ea9f134a4 : q11EdgeS000G018082P03AtanP6 = N3.frac (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanP6_exact : (q11EdgeS000G018082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P03AtanP6 = N3.frac (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa72646ea9f134a4
  have hBridge2 : q11EdgeS000G018082P03AtanP5 = N3.frac (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_789ee89425b19f2d
  have hBridge3 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20058697553 : Int) * (20058697553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402351347522728187809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P03AtanDown ^ 2) = (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanDown) := pow_two q11EdgeS000G018082P03AtanDown
  have hBridge10 : (q11EdgeS000G018082P03AtanDown ^ 2) = N3.frac (402351347522728187809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10544531798968229212297229090682586398214664932053153511283717860377657649728614428407532557715164438049 : Int) * (402351347522728187809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P03AtanP5 * (q11EdgeS000G018082P03AtanDown ^ 2)) = N3.frac (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P03AtanP5 * (q11EdgeS000G018082P03AtanDown ^ 2)) = q11EdgeS000G018082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P03AtanDown ^ 2) 5 q11EdgeS000G018082P03AtanP5 q11EdgeS000G018082P03AtanP6 q11EdgeS000G018082P03AtanP5_exact hBridge19
def q11EdgeS000G018082P03AtanSeries : QI := ⟨((2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Rat) / (45045 * 2 ^ 520)), ((2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082P03AtanShifted : QI := ⟨((2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Rat) / (45045 * 2 ^ 520)), ((2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082P03AtanPositive : QI := ⟨((4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G018082P03AtanValue : QI := ⟨((1707052353473 : Rat) / 1099511627776), ((1707052353475 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2f9e7c6ab8225d13 : q11EdgeS000G018082P03AtanSeries.lo = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76a69f3190e6ac62 : q11EdgeS000G018082P03AtanSeries.hi = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanSeries_exact : atser q11EdgeS000G018082P03AtanRatio = q11EdgeS000G018082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P03AtanRatio q11EdgeS000G018082P03AtanDown q11EdgeS000G018082P03AtanUp q11EdgeS000G018082P03AtanH0 q11EdgeS000G018082P03AtanP6 q11EdgeS000G018082P03AtanSeries
    q11EdgeS000G018082P03AtanDown_exact q11EdgeS000G018082P03AtanUp_exact q11EdgeS000G018082P03AtanH0_exact q11EdgeS000G018082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03AtanDown = N3.frac (20058697553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082P03AtanUp = N3.frac (10029348777) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G018082P03AtanH0 = N3.frac (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_50890864fa55f79d
  have hBridge7 : q11EdgeS000G018082P03AtanP6 = N3.frac (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa72646ea9f134a4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20058697553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20058697553 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20058697553 : Int) * (8946503398804206029765498244627544165441745652464370513695806613983235800327387477163987515019446535008159831441775511203173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (179455205833500110615365044803336315547745770683135457242755429114266747531048963787072119747243122959182504445974034908546410340935669 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanH0) = N3.frac (179455205833500110615365044803336315547745770683135457242755429114266747531048963787072119747243122959182504445974034908546410340935669) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20058697553 : Int) * (4242606578311124232341576241113589887210174145337074023763070632907931554476422067308250490357011517595127810302795617544641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) = N3.frac (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) / (13 : Rat)) = N3.frac (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((179455205833500110615365044803336315547745770683135457242755429114266747531048963787072119747243122959182504445974034908546410340935669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanH0) - ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) / (13 : Rat))) = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((179455205833500110615365044803336315547745770683135457242755429114266747531048963787072119747243122959182504445974034908546410340935669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (85101162190711050511948978807788103465628266125776633080636168756076487946067693517711205407635237024378206653242934642701814294963473 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2820324413352889350966039506938383356496263799089830538883077487655816026445245105796108139454629739529850653969156568637579408850141559559526045202395957326617 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanH0) + ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) / (13 : Rat))) = N3.frac (2820324413352889350966039506938383356496263799089830538883077487655816026445245105796108139454629739529850653969156568637579408850141559559526045202395957326617) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10029348777 : Int) * 1099511627776 - (20058697553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G018082P03AtanUp - q11EdgeS000G018082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2820324413352889350966039506938383356496263799089830538883077487655816026445245105796108139454629739529850653969156568637579408850141559559526045202395957326617 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanH0) + ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P03AtanUp - q11EdgeS000G018082P03AtanDown)) = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P03AtanSeries.lo = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f9e7c6ab8225d13
  have hBridge52 : q11EdgeS000G018082P03AtanSeries.hi = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76a69f3190e6ac62
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanH0) - ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) / (13 : Rat))) = q11EdgeS000G018082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanH0) + ((q11EdgeS000G018082P03AtanDown * q11EdgeS000G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P03AtanUp - q11EdgeS000G018082P03AtanDown)) = q11EdgeS000G018082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_896f58002536e8f8 : q11EdgeS000G018082P03AtanShifted.lo = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f98158d4489549a0 : q11EdgeS000G018082P03AtanShifted.hi = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanShifted_exact : atanS q11EdgeS000G018082P03AtanReduced = q11EdgeS000G018082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P03AtanReduced q11EdgeS000G018082P03AtanRatio q11EdgeS000G018082P03AtanIndex q11EdgeS000G018082P03AtanSeries q11EdgeS000G018082P03AtanShifted
    q11EdgeS000G018082P03AtanIndex_exact q11EdgeS000G018082P03AtanRatio_exact q11EdgeS000G018082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03AtanSeries.lo = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f9e7c6ab8225d13
  have hBridge5 : q11EdgeS000G018082P03AtanSeries.hi = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76a69f3190e6ac62
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P03AtanSeries.lo) = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P03AtanSeries.hi) = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P03AtanShifted.lo = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_896f58002536e8f8
  have hBridge17 : q11EdgeS000G018082P03AtanShifted.hi = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f98158d4489549a0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P03AtanSeries.lo) = q11EdgeS000G018082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P03AtanSeries.hi) = q11EdgeS000G018082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_41b048327d4f6993 : q11EdgeS000G018082P03AtanPositive.lo = N3.frac (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cfd2621f8abf562 : q11EdgeS000G018082P03AtanPositive.hi = N3.frac (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P03AtanPositive_exact : atanP q11EdgeS000G018082P03AtanMagnitude = q11EdgeS000G018082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P03AtanMagnitude q11EdgeS000G018082P03AtanReduced q11EdgeS000G018082P03AtanShifted q11EdgeS000G018082P03AtanPositive
    q11EdgeS000G018082P03AtanReduced_exact q11EdgeS000G018082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03AtanMagnitude = N3.frac (3562487805402345951) (64991459500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64991459500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64991459499999999 rfl
  have hInt7 : (1 : Int) * 64991459500000000 < (3562487805402345951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497496345902345950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P03AtanShifted.lo = N3.frac (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_896f58002536e8f8
  have hBridge24 : q11EdgeS000G018082P03AtanShifted.hi = N3.frac (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f98158d4489549a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2820324413493508514415023377000967403712296975332276142219421113146266751691569975771244481812948927942345649810050972749943170178467013623999586014017798304537 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P03AtanShifted.hi) = N3.frac (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2820324413352889350965449755884401728916215992666692567326060683771564394377996297146628529393163490413772915315681656445000467878034586022452121629331860458727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P03AtanShifted.lo) = N3.frac (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P03AtanPositive.lo = N3.frac (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41b048327d4f6993
  have hBridge46 : q11EdgeS000G018082P03AtanPositive.hi = N3.frac (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cfd2621f8abf562
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P03AtanShifted.hi) = q11EdgeS000G018082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P03AtanShifted.lo) = q11EdgeS000G018082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P03AtanValue_exact : atanI q11EdgeS000G018082P03AtanArgument = q11EdgeS000G018082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P03AtanArgument q11EdgeS000G018082P03AtanMagnitude q11EdgeS000G018082P03AtanPositive q11EdgeS000G018082P03AtanValue
    q11EdgeS000G018082P03AtanMagnitude_exact q11EdgeS000G018082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03AtanArgument = N3.frac (3562487805402345951) (64991459500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64991459500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64991459499999999 rfl
  have hInt7 : (0 : Int) * 64991459500000000 ≤ (3562487805402345951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3562487805402345951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P03AtanPositive.lo = N3.frac (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41b048327d4f6993
  have hBridge10 : q11EdgeS000G018082P03AtanPositive.hi = N3.frac (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cfd2621f8abf562
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707052353473 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2853313986294847474607083090994306695996488145756422192356725651878686401791614627468615284130086605369298709834753046366903743711326672805970524636004890560112748749737951232 rfl
  have hInt13 : (4578481176550453792076460497709749472046281289056445352199897218639076143245166916372031620413601338706638159659675542650090445101176708280792100182503960388134983671770999307 : Int) * 1099511627776 < ((1707052353473 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95683612358786736087799506877677380235484673523774876488771541639120535389356679025722742046320449807935103895765821605300082710861477795773145869263947839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P03AtanPositive.lo) = N3.frac (1707052353473) 1099511627776 := root129_rdn_cert (1707052353473 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707052353475 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2853314002519501200646542358517887435652658805646671770864173217851518918824367165172629646274588239539401993205121152101220479049536510054534951742208468665878453218101428223 rfl
  have hInt17 : (4578481176553135889782733302878245107294932417566007596015760154889993393644356058502352130022063748292557053130980576665313442445518092514786638761649468742267702573613749749 : Int) * 1099511627776 ≤ (1707052353475 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95683596134133010048340239354096640579314013633525297981323975666288018356604141321708379901818815637831820525397715870983347372651640547208718763060369734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G018082P03AtanPositive.hi) = N3.frac (1707052353475) 1099511627776 := root129_rup_cert (1707052353475 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P03AtanValue.lo = N3.frac (1707052353473) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082P03AtanValue.hi = N3.frac (1707052353475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707052353473 : Int) * 1099511627776 = (1707052353473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P03AtanPositive.lo) = q11EdgeS000G018082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707052353475 : Int) * 1099511627776 = (1707052353475 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P03AtanPositive.hi) = q11EdgeS000G018082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P03 : EV := ⟨⟨((-193068733065 : Rat) / 274877906944), ((-772274932255 : Rat) / 1099511627776)⟩, ⟨((634722751167 : Rat) / 1099511627776), ((1269445502339 : Rat) / 2199023255552)⟩, ⟨((1707052353473 : Rat) / 1099511627776), ((1707052353475 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082P03AtU_exact : edge q11EdgeS000G018082P03U q11EdgeS000G018082Y = q11EdgeS000G018082P03 := by
  refine q11Edge082_exact q11EdgeS000G018082P03U q11EdgeS000G018082Y q11EdgeS000G018082P03LogArgument q11EdgeS000G018082P03AtanArgument q11EdgeS000G018082P03LogValue q11EdgeS000G018082P03AtanValue q11EdgeS000G018082P03
    q11EdgeS000G018082P03LogArgument_exact q11EdgeS000G018082P03AtanArgument_exact q11EdgeS000G018082P03LogValue_exact q11EdgeS000G018082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P03U = N3.frac (3562487805402345951) (2000402727809151250) := rfl
  have hBridge5 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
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
  have hInt17 : 0 < (2000402727809151250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000402727809151249 rfl
  have hInt18 : (0 : Int) * 2000402727809151250 ≤ (3562487805402345951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3562487805402345951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P03LogValue.lo = N3.frac (634722751167) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G018082P03LogValue.hi = N3.frac (1269445502339) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634722751167 : Int) * (1099511627776 : Int) = (634722751167 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) = N3.frac (634722751167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269445502339 : Int) * (2199023255552 : Int) = (1269445502339 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) = N3.frac (1269445502339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P03AtanValue.lo = N3.frac (1707052353473) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082P03AtanValue.hi = N3.frac (1707052353475) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634722751167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464788876609 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464788876609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3562487805402345951 : Int) * (-464788876609 : Int) * (2199466059460990553156485120000 : Int) = (-1655804705006218175818469760159 : Int) * 2000402727809151250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1655804705006218175818469760159) (2199466059460990553156485120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1707052353473 : Int) * (13746662871631190957228032 : Int) = (693398899344501024021875 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.lo) = N3.frac (693398899344501024021875) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1655804705006218175818469760159 : Int) * 13746662871631190957228032 + (693398899344501024021875 : Int) * 2199466059460990553156485120000) * (2199466059460990553156485120000 : Int) = (-1544860881111098011974969760159 : Int) * 2199466059460990553156485120000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.lo)) = N3.frac (-1544860881111098011974969760159) (2199466059460990553156485120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269445502339 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929577753213 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929577753213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2000402727809151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4398932118921981106312970240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3562487805402345951 : Int) * (-929577753213 : Int) * (4398932118921981106312970240000 : Int) = (-3311609409994623912609927790563 : Int) * 2000402727809151250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3311609409994623912609927790563) (4398932118921981106312970240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1707052353475 : Int) * (13746662871631190957228032 : Int) = (693398899345313417265625 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.hi) = N3.frac (693398899345313417265625) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4398932118921981106312970240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4398932118921981106312970240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3311609409994623912609927790563 : Int) * 13746662871631190957228032 + (693398899345313417265625 : Int) * 4398932118921981106312970240000) * (4398932118921981106312970240000 : Int) = (-3089721762204123619084927790563 : Int) * 4398932118921981106312970240000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.hi)) = N3.frac (-3089721762204123619084927790563) (4398932118921981106312970240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199466059460990553156485120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-772274932260 : Int) * 2199466059460990553156485120000 ≤ (-1544860881111098011974969760159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476624906147933666899568623616 rfl
  have hInt80 : (-1544860881111098011974969760159 : Int) * 1099511627776 < ((-772274932260 : Int)+1) * 2199466059460990553156485120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1722841153313056886256916496383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.lo))) = N3.frac (-772274932260) 1099511627776 := root129_rdn_cert (-772274932260 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4398932118921981106312970240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-772274932255 : Int)-1) * 4398932118921981106312970240000 < (-3089721762204123619084927790563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3228340627563891440800719962111 rfl
  have hInt84 : (-3089721762204123619084927790563 : Int) * 1099511627776 ≤ (-772274932255 : Int) * 4398932118921981106312970240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170591491358089665512250277888 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.hi))) = N3.frac (-772274932255) 1099511627776 := root129_rup_cert (-772274932255 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P03.g.lo = N3.frac (-193068733065) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-772274932260 : Int) * 274877906944 = (-193068733065 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.lo))) = q11EdgeS000G018082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P03.g.hi = N3.frac (-772274932255) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-772274932255 : Int) * 1099511627776 = (-772274932255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P03AtanValue.hi))) = q11EdgeS000G018082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P03.l.lo = N3.frac (634722751167) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634722751167 : Int) * 1099511627776 = (634722751167 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.lo) = q11EdgeS000G018082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P03.l.hi = N3.frac (1269445502339) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269445502339 : Int) * 2199023255552 = (1269445502339 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P03LogValue.hi) = q11EdgeS000G018082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P03.a.lo = N3.frac (1707052353473) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707052353473 : Int) * 1099511627776 = (1707052353473 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082P03AtanValue.lo = q11EdgeS000G018082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P03.a.hi = N3.frac (1707052353475) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707052353475 : Int) * 1099511627776 = (1707052353475 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082P03AtanValue.hi = q11EdgeS000G018082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P03_exact : edge (q11EdgeS000G018082X - pinnedEdge 3) q11EdgeS000G018082Y = q11EdgeS000G018082P03 := by
  rw [q11EdgeS000G018082P03U_exact]
  exact q11EdgeS000G018082P03AtU_exact

end Li2Lean.P0.Q11Data
end
