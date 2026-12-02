/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G002.Coordinates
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
def q11EdgeS001G002082P05U : Rat := ((956443675446176321917 : Rat) / 625664577208177602500)
def q11EdgeS001G002082P05LogArgument : Rat := ((916962697636868270557536610189382414554889 : Rat) / 391456163173087632261411199182648006250000)
def q11EdgeS001G002082P05AtanArgument : Rat := ((956443675446176321917 : Rat) / 46671118862500000000)
theorem q11EdgeS001G002082P05U_exact : q11EdgeS001G002082X - pinnedEdge 5 = q11EdgeS001G002082P05U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (28 : Int) * 1251329154416355205000) * (625664577208177602500 : Int) = (956443675446176321917 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 5) = N3.frac (956443675446176321917) (625664577208177602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P05U = N3.frac (956443675446176321917) (625664577208177602500) := rfl
  have hInt9 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956443675446176321917 : Int) * 625664577208177602500 = (956443675446176321917 : Int) * 625664577208177602500 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 5) = q11EdgeS001G002082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P05LogArgument_exact : q11EdgeS001G002082P05U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P05LogArgument := by
  have hBridge1 : q11EdgeS001G002082P05U = N3.frac (956443675446176321917) (625664577208177602500) := rfl
  have hInt2 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956443675446176321917 : Int) * (956443675446176321917 : Int) * (391456163173087632261411199182648006250000 : Int) = (914784504300990667263630360189382414554889 : Int) * 625664577208177602500 * 625664577208177602500 := rfl
  have hBridge6 : (q11EdgeS001G002082P05U * q11EdgeS001G002082P05U) = N3.frac (914784504300990667263630360189382414554889) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05U ^ 2) = (q11EdgeS001G002082P05U * q11EdgeS001G002082P05U) := pow_two q11EdgeS001G002082P05U
  have hBridge8 : (q11EdgeS001G002082P05U ^ 2) = N3.frac (914784504300990667263630360189382414554889) (391456163173087632261411199182648006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt10 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18668447545000000 : Int) * (18668447545000000 : Int) * (62632986107694021161825791869223681 : Int) = (348510933740416527025000000000000 : Int) * 250265830883271041 * 250265830883271041 := rfl
  have hBridge14 : (q11EdgeS001G002082Y * q11EdgeS001G002082Y) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G002082Y ^ 2) = (q11EdgeS001G002082Y * q11EdgeS001G002082Y) := pow_two q11EdgeS001G002082Y
  have hBridge16 : (q11EdgeS001G002082Y ^ 2) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := hBridge15.trans hBridge14
  have hInt17 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((914784504300990667263630360189382414554889 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 391456163173087632261411199182648006250000) * (391456163173087632261411199182648006250000 : Int) = (916962697636868270557536610189382414554889 : Int) * 391456163173087632261411199182648006250000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P05U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (916962697636868270557536610189382414554889) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P05LogArgument = N3.frac (916962697636868270557536610189382414554889) (391456163173087632261411199182648006250000) := rfl
  have hInt23 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916962697636868270557536610189382414554889 : Int) * 391456163173087632261411199182648006250000 = (916962697636868270557536610189382414554889 : Int) * 391456163173087632261411199182648006250000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P05U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P05AtanArgument_exact : q11EdgeS001G002082P05U / q11EdgeS001G002082Y = q11EdgeS001G002082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P05U = N3.frac (956443675446176321917) (625664577208177602500) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956443675446176321917 : Int) * 250265830883271041 * (46671118862500000000 : Int) = (956443675446176321917 : Int) * 625664577208177602500 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P05U / q11EdgeS001G002082Y) = N3.frac (956443675446176321917) (46671118862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P05AtanArgument = N3.frac (956443675446176321917) (46671118862500000000) := rfl
  have hInt10 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956443675446176321917 : Int) * 46671118862500000000 = (956443675446176321917 : Int) * 46671118862500000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P05U / q11EdgeS001G002082Y) = q11EdgeS001G002082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P05LogK : Int := 1
def q11EdgeS001G002082P05LogDown : Rat := ((1287770181105 : Rat) / 1099511627776)
def q11EdgeS001G002082P05LogUp : Rat := ((643885090553 : Rat) / 549755813888)
def q11EdgeS001G002082P05LogY : Rat := ((188258553329 : Rat) / 2387281808881)
theorem q11EdgeS001G002082P05LogK_exact : logRed q11EdgeS001G002082P05LogArgument = q11EdgeS001G002082P05LogK := by
  have hBridge1 : q11EdgeS001G002082P05LogArgument = N3.frac (916962697636868270557536610189382414554889) (391456163173087632261411199182648006250000) := rfl
  have hInt2 : (391456163173087632261411199182648006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (144118785577614991476630313174256476304009 : Int) * 916962697636868270557536610189382414554889 + (-337589653288883418023967846217878965323773 : Int) * 391456163173087632261411199182648006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P05LogArgument.num = (916962697636868270557536610189382414554889 : Int) ∧ q11EdgeS001G002082P05LogArgument.den = (391456163173087632261411199182648006250000 : Nat) := N3.canonical hInt2 (144118785577614991476630313174256476304009) (-337589653288883418023967846217878965323773) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916962697636868270557536610189382414554889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916962697636868270557536610189382414554889 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916962697636868270557536610189382414554889 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391456163173087632261411199182648006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391456163173087632261411199182648006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391456163173087632261411199182648006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782912326346175264522822398365296012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916962697636868270557536610189382414554889 : Int) * 1 * (782912326346175264522822398365296012500000 : Int) = (916962697636868270557536610189382414554889 : Int) * 391456163173087632261411199182648006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P05LogArgument / pow2z (1 : Int)) = N3.frac (916962697636868270557536610189382414554889) (782912326346175264522822398365296012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782912326346175264522822398365296012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782912326346175264522822398365296012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916962697636868270557536610189382414554889 : Int) * 3 ≤ (4 : Int) * 782912326346175264522822398365296012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380761212474096246418679762893036806335333 rfl
  have hBridge42 : (q11EdgeS001G002082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782912326346175264522822398365296012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782912326346175264522822398365296012499999 rfl
  have hInt45 : (2 : Int) * 782912326346175264522822398365296012500000 ≤ (916962697636868270557536610189382414554889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185063440218254282626965033837555218664667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916962697636868270557536610189382414554889 : Int) - (Nat.log2 391456163173087632261411199182648006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G002082P05LogDown_exact : rdn (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK) = q11EdgeS001G002082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogArgument = N3.frac (916962697636868270557536610189382414554889) (391456163173087632261411199182648006250000) := rfl
  have hInt10 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782912326346175264522822398365296012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916962697636868270557536610189382414554889 : Int) * 1 * (782912326346175264522822398365296012500000 : Int) = (916962697636868270557536610189382414554889 : Int) * 391456163173087632261411199182648006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK) = N3.frac (916962697636868270557536610189382414554889) (782912326346175264522822398365296012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782912326346175264522822398365296012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287770181105 : Int) * 782912326346175264522822398365296012500000 ≤ (916962697636868270557536610189382414554889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434157392976771985413344295335895076496864 rfl
  have hInt18 : (916962697636868270557536610189382414554889 : Int) * 1099511627776 < ((1287770181105 : Int)+1) * 782912326346175264522822398365296012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348754933369403279109478103029400936003135 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK)) = N3.frac (1287770181105) 1099511627776 := root129_rdn_cert (1287770181105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P05LogDown = N3.frac (1287770181105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287770181105 : Int) * 1099511627776 = (1287770181105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK)) = q11EdgeS001G002082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P05LogUp_exact : rup (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK) = q11EdgeS001G002082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogArgument = N3.frac (916962697636868270557536610189382414554889) (391456163173087632261411199182648006250000) := rfl
  have hInt10 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782912326346175264522822398365296012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916962697636868270557536610189382414554889 : Int) * 1 * (782912326346175264522822398365296012500000 : Int) = (916962697636868270557536610189382414554889 : Int) * 391456163173087632261411199182648006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK) = N3.frac (916962697636868270557536610189382414554889) (782912326346175264522822398365296012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782912326346175264522822398365296012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287770181106 : Int)-1) * 782912326346175264522822398365296012500000 < (916962697636868270557536610189382414554889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434157392976771985413344295335895076496863 rfl
  have hInt18 : (916962697636868270557536610189382414554889 : Int) * 1099511627776 ≤ (1287770181106 : Int) * 782912326346175264522822398365296012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348754933369403279109478103029400936003136 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK)) = N3.frac (1287770181106) 1099511627776 := root129_rup_cert (1287770181106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P05LogUp = N3.frac (643885090553) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287770181106 : Int) * 549755813888 = (643885090553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P05LogArgument / pow2z q11EdgeS001G002082P05LogK)) = q11EdgeS001G002082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P05LogY_exact : logCoordinate q11EdgeS001G002082P05LogDown = q11EdgeS001G002082P05LogY := by
  have hBridge1 : q11EdgeS001G002082P05LogDown = N3.frac (1287770181105) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287770181105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188258553329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P05LogDown - (1 : Rat)) = N3.frac (188258553329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287770181105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387281808881 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P05LogDown + (1 : Rat)) = N3.frac (2387281808881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188258553329 : Int) * 1099511627776 * (2387281808881 : Int) = (188258553329 : Int) * 1099511627776 * (2387281808881 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P05LogDown - (1 : Rat)) / (q11EdgeS001G002082P05LogDown + (1 : Rat))) = N3.frac (188258553329) (2387281808881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P05LogDown = ((q11EdgeS001G002082P05LogDown - (1 : Rat)) / (q11EdgeS001G002082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P05LogDown = N3.frac (188258553329) (2387281808881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt23 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188258553329 : Int) * 2387281808881 = (188258553329 : Int) * 2387281808881 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P05LogDown = q11EdgeS001G002082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P05LogH0 : Rat := ((271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644 : Rat) / 270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045)
def q11EdgeS001G002082P05LogH1 : Rat := ((15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239 : Rat) / 47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845)
def q11EdgeS001G002082P05LogH2 : Rat := ((1673396369780560923705568319470026023606164299173729433611390719699658711264 : Rat) / 8329801382567418210733803484793339329542999810920955819273900282714463917645)
def q11EdgeS001G002082P05LogH3 : Rat := ((293740229518028469067583227552137297061697287436269 : Rat) / 2046234036633351608083872243158243926137636228625023)
def q11EdgeS001G002082P05LogH4 : Rat := ((5728111848297207722548540 : Rat) / 51292029915127254694249449)
def q11EdgeS001G002082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P05LogP1 : Rat := ((35441282901527936982241 : Rat) / 5699114435014139410472161)
def q11EdgeS001G002082P05LogP2 : Rat := ((1256084533706136503684285705379499733949382081 : Rat) / 32479905343386533461648765764416570256152956009921)
def q11EdgeS001G002082P05LogP3 : Rat := ((44517247307312987304962209825723480210265991456068596133489820623521 : Rat) / 185106697390387071349640077439851985100955551353799018206086672949210309281)
def q11EdgeS001G002082P05LogP4 : Rat := ((1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561 : Rat) / 1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241)
def q11EdgeS001G002082P05LogP5 : Rat := ((55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201 : Rat) / 6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801)
def q11EdgeS001G002082P05LogP6 : Rat := ((1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441 : Rat) / 34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961)
theorem q11EdgeS001G002082P05LogH6_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 6 0 = q11EdgeS001G002082P05LogH6 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P05LogH5_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 5 1 = q11EdgeS001G002082P05LogH5 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35441282901527936982241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5699114435014139410472161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH6)) = q11EdgeS001G002082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 5 0 q11EdgeS001G002082P05LogH6 q11EdgeS001G002082P05LogH5 q11EdgeS001G002082P05LogH6_exact hBridge32
theorem q11EdgeS001G002082P05LogH4_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 4 2 = q11EdgeS001G002082P05LogH4 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH4 = N3.frac (5728111848297207722548540) (51292029915127254694249449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35441282901527936982241 : Int) * (1 : Int) * (5699114435014139410472161 : Int) = (3221934809229812452931 : Int) * 5699114435014139410472161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH5) = N3.frac (3221934809229812452931) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51292029915127254694249449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5699114435014139410472161 + (3221934809229812452931 : Int) * 9) * (51292029915127254694249449 : Int) = (5728111848297207722548540 : Int) * 9 * 5699114435014139410472161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH5)) = N3.frac (5728111848297207722548540) (51292029915127254694249449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51292029915127254694249449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51292029915127254694249449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5728111848297207722548540 : Int) * 51292029915127254694249449 = (5728111848297207722548540 : Int) * 51292029915127254694249449 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH5)) = q11EdgeS001G002082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 4 1 q11EdgeS001G002082P05LogH5 q11EdgeS001G002082P05LogH4 q11EdgeS001G002082P05LogH5_exact hBridge32
theorem q11EdgeS001G002082P05LogH3_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 3 3 = q11EdgeS001G002082P05LogH3 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH3 = N3.frac (293740229518028469067583227552137297061697287436269) (2046234036633351608083872243158243926137636228625023) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P05LogH4 = N3.frac (5728111848297207722548540) (51292029915127254694249449) := rfl
  have hInt19 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51292029915127254694249449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292319148090478801154838891879749132305376604089289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35441282901527936982241 : Int) * (5728111848297207722548540 : Int) * (292319148090478801154838891879749132305376604089289 : Int) = (203011632507095416106333667484023536617240478140 : Int) * 5699114435014139410472161 * 51292029915127254694249449 := rfl
  have hBridge23 : ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH4) = N3.frac (203011632507095416106333667484023536617240478140) (292319148090478801154838891879749132305376604089289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292319148090478801154838891879749132305376604089289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2046234036633351608083872243158243926137636228625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292319148090478801154838891879749132305376604089289 + (203011632507095416106333667484023536617240478140 : Int) * 7) * (2046234036633351608083872243158243926137636228625023 : Int) = (293740229518028469067583227552137297061697287436269 : Int) * 7 * 292319148090478801154838891879749132305376604089289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH4)) = N3.frac (293740229518028469067583227552137297061697287436269) (2046234036633351608083872243158243926137636228625023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2046234036633351608083872243158243926137636228625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2046234036633351608083872243158243926137636228625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293740229518028469067583227552137297061697287436269 : Int) * 2046234036633351608083872243158243926137636228625023 = (293740229518028469067583227552137297061697287436269 : Int) * 2046234036633351608083872243158243926137636228625023 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH4)) = q11EdgeS001G002082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 3 2 q11EdgeS001G002082P05LogH4 q11EdgeS001G002082P05LogH3 q11EdgeS001G002082P05LogH4_exact hBridge32
theorem q11EdgeS001G002082P05LogH2_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 2 4 = q11EdgeS001G002082P05LogH2 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH2 = N3.frac (1673396369780560923705568319470026023606164299173729433611390719699658711264) (8329801382567418210733803484793339329542999810920955819273900282714463917645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P05LogH3 = N3.frac (293740229518028469067583227552137297061697287436269) (2046234036633351608083872243158243926137636228625023) := rfl
  have hInt19 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2046234036633351608083872243158243926137636228625023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1665960276513483642146760696958667865908599962184191163854780056542892783529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35441282901527936982241 : Int) * (293740229518028469067583227552137297061697287436269 : Int) * (1665960276513483642146760696958667865908599962184191163854780056542892783529 : Int) = (1487218653415456311761524502271631539512867397907653951322132631353185547 : Int) * 5699114435014139410472161 * 2046234036633351608083872243158243926137636228625023 := rfl
  have hBridge23 : ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH3) = N3.frac (1487218653415456311761524502271631539512867397907653951322132631353185547) (1665960276513483642146760696958667865908599962184191163854780056542892783529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1665960276513483642146760696958667865908599962184191163854780056542892783529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8329801382567418210733803484793339329542999810920955819273900282714463917645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1665960276513483642146760696958667865908599962184191163854780056542892783529 + (1487218653415456311761524502271631539512867397907653951322132631353185547 : Int) * 5) * (8329801382567418210733803484793339329542999810920955819273900282714463917645 : Int) = (1673396369780560923705568319470026023606164299173729433611390719699658711264 : Int) * 5 * 1665960276513483642146760696958667865908599962184191163854780056542892783529 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH3)) = N3.frac (1673396369780560923705568319470026023606164299173729433611390719699658711264) (8329801382567418210733803484793339329542999810920955819273900282714463917645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8329801382567418210733803484793339329542999810920955819273900282714463917645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8329801382567418210733803484793339329542999810920955819273900282714463917645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1673396369780560923705568319470026023606164299173729433611390719699658711264 : Int) * 8329801382567418210733803484793339329542999810920955819273900282714463917645 = (1673396369780560923705568319470026023606164299173729433611390719699658711264 : Int) * 8329801382567418210733803484793339329542999810920955819273900282714463917645 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH3)) = q11EdgeS001G002082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 2 3 q11EdgeS001G002082P05LogH3 q11EdgeS001G002082P05LogH2 q11EdgeS001G002082P05LogH3_exact hBridge32
theorem q11EdgeS001G002082P05LogH1_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 1 5 = q11EdgeS001G002082P05LogH1 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH1 = N3.frac (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239) (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P05LogH2 = N3.frac (1673396369780560923705568319470026023606164299173729433611390719699658711264) (8329801382567418210733803484793339329542999810920955819273900282714463917645) := rfl
  have hInt19 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8329801382567418210733803484793339329542999810920955819273900282714463917645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35441282901527936982241 : Int) * (1673396369780560923705568319470026023606164299173729433611390719699658711264 : Int) * (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) = (59307314147782714817069917900765703870247032477858920812242805999887833909937890226766343314662624 : Int) * 5699114435014139410472161 * 8329801382567418210733803484793339329542999810920955819273900282714463917645 := rfl
  have hBridge23 : ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH2) = N3.frac (59307314147782714817069917900765703870247032477858920812242805999887833909937890226766343314662624) (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 + (59307314147782714817069917900765703870247032477858920812242805999887833909937890226766343314662624 : Int) * 3) * (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) = (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239 : Int) * 3 * 47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH2)) = N3.frac (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239) (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239 : Int) * 47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 = (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239 : Int) * 47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH2)) = q11EdgeS001G002082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 1 4 q11EdgeS001G002082P05LogH2 q11EdgeS001G002082P05LogH1 q11EdgeS001G002082P05LogH2_exact hBridge32
theorem q11EdgeS001G002082P05LogH0_exact : hsum (q11EdgeS001G002082P05LogY ^ 2) 0 6 = q11EdgeS001G002082P05LogH0 := by
  have hBridge1 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt2 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge6 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge8 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P05LogH0 = N3.frac (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644) (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P05LogH1 = N3.frac (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239) (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845) := rfl
  have hInt19 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35441282901527936982241 : Int) * (15883471080878019036941932021886255558197226150096169398063583647871031599015894708634610639071056239 : Int) * (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) = (562930592035635595950673518508174979570438354862983384517169131834022419083527624371096207337170864313597275217386055251599 : Int) * 5699114435014139410472161 * 47472491300190708966374586311956469562980937352854931431754022525613431295317870455223532887269180845 := rfl
  have hBridge23 : ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH1) = N3.frac (562930592035635595950673518508174979570438354862983384517169131834022419083527624371096207337170864313597275217386055251599) (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 + (562930592035635595950673518508174979570438354862983384517169131834022419083527624371096207337170864313597275217386055251599 : Int) * 1) * (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) = (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644 : Int) * 1 * 270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH1)) = N3.frac (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644) (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644 : Int) * 270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 = (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644 : Int) * 270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P05LogY ^ 2) * q11EdgeS001G002082P05LogH1)) = q11EdgeS001G002082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 0 5 q11EdgeS001G002082P05LogH1 q11EdgeS001G002082P05LogH0 q11EdgeS001G002082P05LogH1_exact hBridge32
theorem q11EdgeS001G002082P05LogP0_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P05LogP0 := by
  have hBridge1 : q11EdgeS001G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P05LogP1_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P05LogP1 := by
  have hBridge1 : q11EdgeS001G002082P05LogP1 = N3.frac (35441282901527936982241) (5699114435014139410472161) := rfl
  have hBridge2 : q11EdgeS001G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt4 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge8 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge10 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35441282901527936982241 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 1 * 5699114435014139410472161 := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogP0 * (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35441282901527936982241 : Int) * 5699114435014139410472161 = (35441282901527936982241 : Int) * 5699114435014139410472161 := rfl
  have hBridge19 : (q11EdgeS001G002082P05LogP0 * (q11EdgeS001G002082P05LogY ^ 2)) = q11EdgeS001G002082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 0 q11EdgeS001G002082P05LogP0 q11EdgeS001G002082P05LogP1 q11EdgeS001G002082P05LogP0_exact hBridge19
theorem q11EdgeS001G002082P05LogP2_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P05LogP2 := by
  have hBridge1 : q11EdgeS001G002082P05LogP2 = N3.frac (1256084533706136503684285705379499733949382081) (32479905343386533461648765764416570256152956009921) := rfl
  have hBridge2 : q11EdgeS001G002082P05LogP1 = N3.frac (35441282901527936982241) (5699114435014139410472161) := rfl
  have hBridge3 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt4 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge8 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge10 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge9.trans hBridge8
  have hInt11 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32479905343386533461648765764416570256152956009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35441282901527936982241 : Int) * (35441282901527936982241 : Int) * (32479905343386533461648765764416570256152956009921 : Int) = (1256084533706136503684285705379499733949382081 : Int) * 5699114435014139410472161 * 5699114435014139410472161 := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogP1 * (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (1256084533706136503684285705379499733949382081) (32479905343386533461648765764416570256152956009921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32479905343386533461648765764416570256152956009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32479905343386533461648765764416570256152956009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256084533706136503684285705379499733949382081 : Int) * 32479905343386533461648765764416570256152956009921 = (1256084533706136503684285705379499733949382081 : Int) * 32479905343386533461648765764416570256152956009921 := rfl
  have hBridge19 : (q11EdgeS001G002082P05LogP1 * (q11EdgeS001G002082P05LogY ^ 2)) = q11EdgeS001G002082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 1 q11EdgeS001G002082P05LogP1 q11EdgeS001G002082P05LogP2 q11EdgeS001G002082P05LogP1_exact hBridge19
theorem q11EdgeS001G002082P05LogP3_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P05LogP3 := by
  have hBridge1 : q11EdgeS001G002082P05LogP3 = N3.frac (44517247307312987304962209825723480210265991456068596133489820623521) (185106697390387071349640077439851985100955551353799018206086672949210309281) := rfl
  have hBridge2 : q11EdgeS001G002082P05LogP2 = N3.frac (1256084533706136503684285705379499733949382081) (32479905343386533461648765764416570256152956009921) := rfl
  have hBridge3 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt4 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge8 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge10 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge9.trans hBridge8
  have hInt11 : (32479905343386533461648765764416570256152956009921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185106697390387071349640077439851985100955551353799018206086672949210309281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1256084533706136503684285705379499733949382081 : Int) * (35441282901527936982241 : Int) * (185106697390387071349640077439851985100955551353799018206086672949210309281 : Int) = (44517247307312987304962209825723480210265991456068596133489820623521 : Int) * 32479905343386533461648765764416570256152956009921 * 5699114435014139410472161 := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogP2 * (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (44517247307312987304962209825723480210265991456068596133489820623521) (185106697390387071349640077439851985100955551353799018206086672949210309281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185106697390387071349640077439851985100955551353799018206086672949210309281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185106697390387071349640077439851985100955551353799018206086672949210309281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44517247307312987304962209825723480210265991456068596133489820623521 : Int) * 185106697390387071349640077439851985100955551353799018206086672949210309281 = (44517247307312987304962209825723480210265991456068596133489820623521 : Int) * 185106697390387071349640077439851985100955551353799018206086672949210309281 := rfl
  have hBridge19 : (q11EdgeS001G002082P05LogP2 * (q11EdgeS001G002082P05LogY ^ 2)) = q11EdgeS001G002082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 2 q11EdgeS001G002082P05LogP2 q11EdgeS001G002082P05LogP3 q11EdgeS001G002082P05LogP2_exact hBridge19
theorem q11EdgeS001G002082P05LogP4_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P05LogP4 := by
  have hBridge1 : q11EdgeS001G002082P05LogP4 = N3.frac (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561) (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241) := rfl
  have hBridge2 : q11EdgeS001G002082P05LogP3 = N3.frac (44517247307312987304962209825723480210265991456068596133489820623521) (185106697390387071349640077439851985100955551353799018206086672949210309281) := rfl
  have hBridge3 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt4 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge8 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge10 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge9.trans hBridge8
  have hInt11 : (185106697390387071349640077439851985100955551353799018206086672949210309281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44517247307312987304962209825723480210265991456068596133489820623521 : Int) * (35441282901527936982241 : Int) * (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 : Int) = (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561 : Int) * 185106697390387071349640077439851985100955551353799018206086672949210309281 * 5699114435014139410472161 := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogP3 * (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561) (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561 : Int) * 1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 = (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561 : Int) * 1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 := rfl
  have hBridge19 : (q11EdgeS001G002082P05LogP3 * (q11EdgeS001G002082P05LogY ^ 2)) = q11EdgeS001G002082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 3 q11EdgeS001G002082P05LogP3 q11EdgeS001G002082P05LogP4 q11EdgeS001G002082P05LogP3_exact hBridge19
theorem q11EdgeS001G002082P05LogP5_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P05LogP5 := by
  have hBridge1 : q11EdgeS001G002082P05LogP5 = N3.frac (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201) (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801) := rfl
  have hBridge2 : q11EdgeS001G002082P05LogP4 = N3.frac (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561) (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241) := rfl
  have hBridge3 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt4 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge8 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge10 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge9.trans hBridge8
  have hInt11 : (1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1577748355815762370427686341195836261750251060330519940506156237290555992410295081723890561 : Int) * (35441282901527936982241 : Int) * (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 : Int) = (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201 : Int) * 1054944251115349088141657473599032656955131941174554031816756056124742917673730454560522953050426241 * 5699114435014139410472161 := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogP4 * (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201) (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201 : Int) * 6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 = (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201 : Int) * 6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 := rfl
  have hBridge19 : (q11EdgeS001G002082P05LogP4 * (q11EdgeS001G002082P05LogY ^ 2)) = q11EdgeS001G002082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 4 q11EdgeS001G002082P05LogP4 q11EdgeS001G002082P05LogP5 q11EdgeS001G002082P05LogP4_exact hBridge19
theorem q11EdgeS001G002082P05LogP6_exact : (q11EdgeS001G002082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P05LogP6 := by
  have hBridge1 : q11EdgeS001G002082P05LogP6 = N3.frac (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441) (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961) := rfl
  have hBridge2 : q11EdgeS001G002082P05LogP5 = N3.frac (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201) (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801) := rfl
  have hBridge3 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hInt4 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge8 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge10 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge9.trans hBridge8
  have hInt11 : (6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55917425825886994511023061068839601103451557712171961897515377463341575644591712497187450228110232715768084527201 : Int) * (35441282901527936982241 : Int) * (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 : Int) = (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441 : Int) * 6012248009666667128083973843215113791194229626009542557875278667834121287742535961358487804756775321989230640331500114376801 * 5699114435014139410472161 := rfl
  have hBridge15 : (q11EdgeS001G002082P05LogP5 * (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441) (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441 : Int) * 34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 = (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441 : Int) * 34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 := rfl
  have hBridge19 : (q11EdgeS001G002082P05LogP5 * (q11EdgeS001G002082P05LogY ^ 2)) = q11EdgeS001G002082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05LogY ^ 2) 5 q11EdgeS001G002082P05LogP5 q11EdgeS001G002082P05LogP6 q11EdgeS001G002082P05LogP5_exact hBridge19
def q11EdgeS001G002082P05LogPositive : QI := ⟨((935896881393 : Rat) / 1099511627776), ((935896881395 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P05LogPositive_exact : logPos q11EdgeS001G002082P05LogArgument q11EdgeS001G002082P05LogK = q11EdgeS001G002082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P05LogArgument q11EdgeS001G002082P05LogK q11EdgeS001G002082P05LogDown q11EdgeS001G002082P05LogUp q11EdgeS001G002082P05LogY q11EdgeS001G002082P05LogH0 q11EdgeS001G002082P05LogP6 q11EdgeS001G002082P05LogPositive
    q11EdgeS001G002082P05LogDown_exact q11EdgeS001G002082P05LogUp_exact q11EdgeS001G002082P05LogY_exact q11EdgeS001G002082P05LogH0_exact q11EdgeS001G002082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05LogDown = N3.frac (1287770181105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P05LogUp = N3.frac (643885090553) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G002082P05LogY = N3.frac (188258553329) (2387281808881) := rfl
  have hBridge7 : q11EdgeS001G002082P05LogH0 = N3.frac (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644) (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045) := rfl
  have hBridge8 : q11EdgeS001G002082P05LogP6 = N3.frac (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441) (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287770181105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287770181104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387281808881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387281808880 rfl
  have hInt15 : (0 : Int) * 2387281808881 ≤ (188258553329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188258553329 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G002082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188258553329 : Int) * (271114091027035656359729496463188295583310771525292398488904709184369480367497645885503047421392060353828976090134891202207644 : Int) * (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) = (51039546563856552493582653417929450629439326043574393673241786208784857913004574086217932880972153129538498904610125326194420670505446876 : Int) * 2387281808881 * 270551160435000020763778822944680120603740333170429415104387540052535457948414118261131951214054889489515378814917505146956045 := rfl
  have hBridge21 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0) = N3.frac (51039546563856552493582653417929450629439326043574393673241786208784857913004574086217932880972153129538498904610125326194420670505446876) (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51039546563856552493582653417929450629439326043574393673241786208784857913004574086217932880972153129538498904610125326194420670505446876 : Int) * (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) = (102079093127713104987165306835858901258878652087148787346483572417569715826009148172435865761944306259076997809220250652388841341010893752 : Int) * 1 * 645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) = N3.frac (102079093127713104987165306835858901258878652087148787346483572417569715826009148172435865761944306259076997809220250652388841341010893752) (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81798992280040245730054601862045162273895690462820110103627756956159911396753894170730882313216986873767258256299510255067979628330984062555427634841385948750641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188258553329 : Int) * (1981785307820465418767006207254982584769659855392445261797729977313915243708954886302473363409635168966008110563666303131812501218437441 : Int) * (81798992280040245730054601862045162273895690462820110103627756956159911396753894170730882313216986873767258256299510255067979628330984062555427634841385948750641 : Int) = (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * 2387281808881 * 34264489418776331810472479224379406856024361336172276384414177826085549734131985164845106289599995239703038213794797027462944352624216909331674736961 := rfl
  have hBridge31 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) = N3.frac (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089) (81798992280040245730054601862045162273895690462820110103627756956159911396753894170730882313216986873767258256299510255067979628330984062555427634841385948750641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387281808881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188258553329 : Int) * (188258553329 : Int) * (5699114435014139410472161 : Int) = (35441282901527936982241 : Int) * 2387281808881 * 2387281808881 := rfl
  have hBridge36 : (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) = N3.frac (35441282901527936982241) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G002082P05LogY ^ 2) = (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogY) := pow_two q11EdgeS001G002082P05LogY
  have hBridge38 : (q11EdgeS001G002082P05LogY ^ 2) = N3.frac (35441282901527936982241) (5699114435014139410472161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5699114435014139410472161 - (35441282901527936982241 : Int) * 1) * (5699114435014139410472161 : Int) = (5663673152112611473489920 : Int) * 1 * 5699114435014139410472161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2)) = N3.frac (5663673152112611473489920) (5699114435014139410472161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81798992280040245730054601862045162273895690462820110103627756956159911396753894170730882313216986873767258256299510255067979628330984062555427634841385948750641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5699114435014139410472161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81290306016671748628830877311639276209238235838731798224326584948094342617478100489394970479082274426830781903398346504931509463705555449464691057040589083115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5663673152112611473489920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * 5699114435014139410472161 * (81290306016671748628830877311639276209238235838731798224326584948094342617478100489394970479082274426830781903398346504931509463705555449464691057040589083115520 : Int) = (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * 81798992280040245730054601862045162273895690462820110103627756956159911396753894170730882313216986873767258256299510255067979628330984062555427634841385948750641 * (5663673152112611473489920 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))) = N3.frac (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089) (81290306016671748628830877311639276209238235838731798224326584948094342617478100489394970479082274426830781903398346504931509463705555449464691057040589083115520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81290306016671748628830877311639276209238235838731798224326584948094342617478100489394970479082274426830781903398346504931509463705555449464691057040589083115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * (40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 : Int) = (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * 1 * 81290306016671748628830877311639276209238235838731798224326584948094342617478100489394970479082274426830781903398346504931509463705555449464691057040589083115520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2)))) = N3.frac (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089) (40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G002082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G002082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G002082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G002082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643885090553 : Int) * 1099511627776 - (1287770181105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G002082P05LogUp - q11EdgeS001G002082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287770181105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287770181105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287770181105 : Int) = (1 : Int) * 1099511627776 * (1287770181105 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G002082P05LogUp - q11EdgeS001G002082P05LogDown) / q11EdgeS001G002082P05LogDown) = N3.frac (1) (1287770181105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((102079093127713104987165306835858901258878652087148787346483572417569715826009148172435865761944306259076997809220250652388841341010893752 : Int) * 40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 - (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * 645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645) * (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 : Int) = (19271420637979937301361222893065065874157687130432466636453280874553859181689678931940386509136068291824154629558581887869195395215698934006896136694182145726061 : Int) * 645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 * 40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) = N3.frac (19271420637979937301361222893065065874157687130432466636453280874553859181689678931940386509136068291824154629558581887869195395215698934006896136694182145726061) (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G002082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19271420637979937301361222893065065874157687130432466636453280874553859181689678931940386509136068291824154629558581887869195395215698934006896136694182145726061 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280) * (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 : Int) = (9898246791023894210399391691306868621970527295000842467366561261430068998184896218594358351317242466000549427991845997057060262522412106873820045149905467977798617273331476701 : Int) * 121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogK : Rat) * L2.lo)) = N3.frac (9898246791023894210399391691306868621970527295000842467366561261430068998184896218594358351317242466000549427991845997057060262522412106873820045149905467977798617273331476701) (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24387091805001524588649263193491782862771470751619539467297975484428302785243430146818491143724682328049234571019503951479452839111666634839407317112176724934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((102079093127713104987165306835858901258878652087148787346483572417569715826009148172435865761944306259076997809220250652388841341010893752 : Int) * 40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 + (373088035058947769796548755494186165635825273067589084541861315345293673081568315217829313310054799729221163670796500977900603477060082464548791089 : Int) * 645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645) * (24387091805001524588649263193491782862771470751619539467297975484428302785243430146818491143724682328049234571019503951479452839111666634839407317112176724934656 : Int) = (3854284127596435165914315315936769033338130449485256317618337281812222069916350138795775183805475053540802991671391442970244034844313267525551699437793887694519 : Int) * 645881863678120488392226467644376985310818460385520339749933110056254685821481765427713738808914000611352828221344207794016854838597635645 * 40645153008335874314415438655819638104619117919365899112163292474047171308739050244697485239541137213415390951699173252465754731852777724732345528520294541557760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) = N3.frac (3854284127596435165914315315936769033338130449485256317618337281812222069916350138795775183805475053540802991671391442970244034844313267525551699437793887694519) (24387091805001524588649263193491782862771470751619539467297975484428302785243430146818491143724682328049234571019503951479452839111666634839407317112176724934656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24387091805001524588649263193491782862771470751619539467297975484428302785243430146818491143724682328049234571019503951479452839111666634839407317112176724934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287770181105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3854284127596435165914315315936769033338130449485256317618337281812222069916350138795775183805475053540802991671391442970244034844313267525551699437793887694519 : Int) * 1287770181105 + (1 : Int) * 24387091805001524588649263193491782862771470751619539467297975484428302785243430146818491143724682328049234571019503951479452839111666634839407317112176724934656) * (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 : Int) = (19271420638076863112142740151511630904901918852147946874315861561229004417665093459917223236847872298880008016521088522491635038320018158718047348938454626429331 : Int) * 24387091805001524588649263193491782862771470751619539467297975484428302785243430146818491143724682328049234571019503951479452839111666634839407317112176724934656 * 1287770181105 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogUp - q11EdgeS001G002082P05LogDown) / q11EdgeS001G002082P05LogDown)) = N3.frac (19271420638076863112142740151511630904901918852147946874315861561229004417665093459917223236847872298880008016521088522491635038320018158718047348938454626429331) (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G002082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19271420638076863112142740151511630904901918852147946874315861561229004417665093459917223236847872298880008016521088522491635038320018158718047348938454626429331 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280) * (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 : Int) = (9898246791033137776044938863612125718612780983592126184729579110439892123386303117607780195955878211791979504846659577213642695837633582901170325572100026491198412479931750179 : Int) * 121935459025007622943246315967458914313857353758097697336489877422141513926217150734092455718623411640246172855097519757397264195558333174197036585560883624673280 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogUp - q11EdgeS001G002082P05LogDown) / q11EdgeS001G002082P05LogDown)) + ((q11EdgeS001G002082P05LogK : Rat) * L2.hi)) = N3.frac (9898246791033137776044938863612125718612780983592126184729579110439892123386303117607780195955878211791979504846659577213642695837633582901170325572100026491198412479931750179) (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935896881393 : Int) * 11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 ≤ (9898246791023894210399391691306868621970527295000842467366561261430068998184896218594358351317242466000549427991845997057060262522412106873820045149905467977798617273331476701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4106402169692001546180285989852814913944514366645827808723659631782129355279125523182806664264408406235751147324406944696263992156170109622789154127649603322722661934328446976 rfl
  have hInt114 : (9898246791023894210399391691306868621970527295000842467366561261430068998184896218594358351317242466000549427991845997057060262522412106873820045149905467977798617273331476701 : Int) * 1099511627776 < ((935896881393 : Int)+1) * 11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7522269383443643647229282412195192508870556144037012284554259891661237069874335049450217143129944663093145647480883254335304935185132111122014902570280124677277338065671553023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogK : Rat) * L2.lo))) = N3.frac (935896881393) 1099511627776 := root129_rdn_cert (935896881393 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935896881395 : Int)-1) * 11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 < (9898246791033137776044938863612125718612780983592126184729579110439892123386303117607780195955878211791979504846659577213642695837633582901170325572100026491198412479931750179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641138525946240020317894279104904575272004299219057183978554312385110309689565820932750211945080530427716291513320961210832289600136612015188646667607410796831572696869371903 rfl
  have hInt118 : (9898246791033137776044938863612125718612780983592126184729579110439892123386303117607780195955878211791979504846659577213642695837633582901170325572100026491198412479931750179 : Int) * 1099511627776 ≤ (935896881395 : Int) * 11628671553135645193409568402048007422815070510682840093277919523443366425153460572633023807394353069328896794805290199031568927341302220744804056697929728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8987533027189405173091674122943102847543066211463782909299365211058256115463894751700273595449272538901180503291969237820736637741165608729615410030322317203168427303130628096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogUp - q11EdgeS001G002082P05LogDown) / q11EdgeS001G002082P05LogDown)) + ((q11EdgeS001G002082P05LogK : Rat) * L2.hi))) = N3.frac (935896881395) 1099511627776 := root129_rup_cert (935896881395 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G002082P05LogPositive.lo = N3.frac (935896881393) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G002082P05LogPositive.hi = N3.frac (935896881395) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935896881393 : Int) * 1099511627776 = (935896881393 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogK : Rat) * L2.lo))) = q11EdgeS001G002082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935896881395 : Int) * 1099511627776 = (935896881395 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P05LogY * q11EdgeS001G002082P05LogP6) / ((1 : Rat) - (q11EdgeS001G002082P05LogY ^ 2))))) + ((q11EdgeS001G002082P05LogUp - q11EdgeS001G002082P05LogDown) / q11EdgeS001G002082P05LogDown)) + ((q11EdgeS001G002082P05LogK : Rat) * L2.hi))) = q11EdgeS001G002082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G002082P05LogValue : QI := ⟨((935896881393 : Rat) / 1099511627776), ((935896881395 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P05LogValue_exact : logI q11EdgeS001G002082P05LogArgument = q11EdgeS001G002082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P05LogArgument q11EdgeS001G002082P05LogK q11EdgeS001G002082P05LogPositive q11EdgeS001G002082P05LogValue q11EdgeS001G002082P05LogK_exact q11EdgeS001G002082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05LogArgument = N3.frac (916962697636868270557536610189382414554889) (391456163173087632261411199182648006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391456163173087632261411199182648006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391456163173087632261411199182648006249999 rfl
  have hInt7 : (0 : Int) * 391456163173087632261411199182648006250000 < (916962697636868270557536610189382414554889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916962697636868270557536610189382414554888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P05LogPositive.lo = N3.frac (935896881393) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082P05LogPositive.hi = N3.frac (935896881395) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082P05LogValue.lo = N3.frac (935896881393) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082P05LogValue.hi = N3.frac (935896881395) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935896881393 : Int) * 1099511627776 = (935896881393 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082P05LogPositive.lo = q11EdgeS001G002082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935896881395 : Int) * 1099511627776 = (935896881395 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082P05LogPositive.hi = q11EdgeS001G002082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P05AtanMagnitude : Rat := ((956443675446176321917 : Rat) / 46671118862500000000)
def q11EdgeS001G002082P05AtanReduced : Rat := ((46671118862500000000 : Rat) / 956443675446176321917)
def q11EdgeS001G002082P05AtanRatio : Rat := ((46671118862500000000 : Rat) / 956443675446176321917)
def q11EdgeS001G002082P05AtanDown : Rat := ((26826168225 : Rat) / 549755813888)
def q11EdgeS001G002082P05AtanUp : Rat := ((53652336451 : Rat) / 1099511627776)
def q11EdgeS001G002082P05AtanIndex : Nat := 0
theorem q11EdgeS001G002082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P05AtanArgument = q11EdgeS001G002082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P05AtanArgument = N3.frac (956443675446176321917) (46671118862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt5 : (0 : Int) * 46671118862500000000 ≤ (956443675446176321917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956443675446176321917 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P05AtanMagnitude = N3.frac (956443675446176321917) (46671118862500000000) := rfl
  have hInt8 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956443675446176321917 : Int) * 46671118862500000000 = (956443675446176321917 : Int) * 46671118862500000000 := rfl
  have hBridge11 : q11EdgeS001G002082P05AtanArgument = q11EdgeS001G002082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P05AtanMagnitude = q11EdgeS001G002082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P05AtanMagnitude = N3.frac (956443675446176321917) (46671118862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt5 : (1 : Int) * 46671118862500000000 < (956443675446176321917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 909772556583676321916 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 46671118862500000000 * (956443675446176321917 : Int) = (46671118862500000000 : Int) * 1 * (956443675446176321917 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P05AtanMagnitude) = N3.frac (46671118862500000000) (956443675446176321917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P05AtanReduced = N3.frac (46671118862500000000) (956443675446176321917) := rfl
  have hInt14 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (46671118862500000000 : Int) * 956443675446176321917 = (46671118862500000000 : Int) * 956443675446176321917 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P05AtanMagnitude) = q11EdgeS001G002082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P05AtanIndex_exact : atIdx q11EdgeS001G002082P05AtanReduced = q11EdgeS001G002082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P05AtanReduced = N3.frac (46671118862500000000) (956443675446176321917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956443675446176321917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956443675446176321916 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (46671118862500000000 : Int) * 8 < (1 : Int) * 956443675446176321917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583074724546176321916 rfl
  have hBridge13 : q11EdgeS001G002082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P05AtanIndex]
theorem q11EdgeS001G002082P05AtanRatio_exact : (q11EdgeS001G002082P05AtanReduced - (q11EdgeS001G002082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P05AtanReduced * ((q11EdgeS001G002082P05AtanIndex : Rat) / 4)) = q11EdgeS001G002082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P05AtanReduced = N3.frac (46671118862500000000) (956443675446176321917) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((46671118862500000000 : Int) * 1 - (0 : Int) * 956443675446176321917) * (956443675446176321917 : Int) = (46671118862500000000 : Int) * 956443675446176321917 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P05AtanReduced - ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (46671118862500000000) (956443675446176321917) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46671118862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956443675446176321917 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P05AtanReduced * ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P05AtanReduced * ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46671118862500000000 : Int) * 1 * (956443675446176321917 : Int) = (46671118862500000000 : Int) * 956443675446176321917 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P05AtanReduced - ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P05AtanReduced * ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (46671118862500000000) (956443675446176321917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P05AtanRatio = N3.frac (46671118862500000000) (956443675446176321917) := rfl
  have hInt35 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956443675446176321917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (46671118862500000000 : Int) * 956443675446176321917 = (46671118862500000000 : Int) * 956443675446176321917 := rfl
  have hBridge38 : ((q11EdgeS001G002082P05AtanReduced - ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P05AtanReduced * ((q11EdgeS001G002082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P05AtanDown_exact : rdn q11EdgeS001G002082P05AtanRatio = q11EdgeS001G002082P05AtanDown := by
  have hBridge1 : q11EdgeS001G002082P05AtanRatio = N3.frac (46671118862500000000) (956443675446176321917) := rfl
  have hInt2 : 0 < (956443675446176321917 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53652336450 : Int) * 956443675446176321917 ≤ (46671118862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121696635285607025350 rfl
  have hInt4 : (46671118862500000000 : Int) * 1099511627776 < ((53652336450 : Int)+1) * 956443675446176321917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834747040160569296566 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P05AtanRatio) = N3.frac (53652336450) 1099511627776 := root129_rdn_cert (53652336450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53652336450 : Int) * 549755813888 = (26826168225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P05AtanRatio) = q11EdgeS001G002082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P05AtanUp_exact : rup q11EdgeS001G002082P05AtanRatio = q11EdgeS001G002082P05AtanUp := by
  have hBridge1 : q11EdgeS001G002082P05AtanRatio = N3.frac (46671118862500000000) (956443675446176321917) := rfl
  have hInt2 : 0 < (956443675446176321917 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53652336451 : Int)-1) * 956443675446176321917 < (46671118862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121696635285607025349 rfl
  have hInt4 : (46671118862500000000 : Int) * 1099511627776 ≤ (53652336451 : Int) * 956443675446176321917 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834747040160569296567 rfl
  have hBridge5 : (rup q11EdgeS001G002082P05AtanRatio) = N3.frac (53652336451) 1099511627776 := root129_rup_cert (53652336451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P05AtanUp = N3.frac (53652336451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53652336451 : Int) * 1099511627776 = (53652336451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P05AtanRatio) = q11EdgeS001G002082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P05AtanH0 : Rat := ((194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G002082P05AtanH1 : Rat := ((641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G002082P05AtanH2 : Rat := ((2122129132881545976271442144191851632897529873296837683766018579549211293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G002082P05AtanH3 : Rat := ((1002925177443809748234220202167223442596413537671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G002082P05AtanH4 : Rat := ((3318069214225506233586359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G002082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P05AtanP1 : Rat := ((719643301635999650625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G002082P05AtanP2 : Rat := ((517886481589562377425738981845122062890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G002082P05AtanP3 : Rat := ((372693537483764017790438849948817091422479826812041777587890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G002082P05AtanP4 : Rat := ((268206407813216131297603397140475805749366637449651905496826505090755517730712890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G002082P05AtanP5 : Rat := ((193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G002082P05AtanP6 : Rat := ((138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G002082P05AtanH6_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 6 0 = q11EdgeS001G002082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P05AtanH5_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 5 1 = q11EdgeS001G002082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-719643301635999650625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH6)) = q11EdgeS001G002082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P05AtanDown ^ 2) 5 0 q11EdgeS001G002082P05AtanH6 q11EdgeS001G002082P05AtanH5 q11EdgeS001G002082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9b99f4cfd7d58b5 : q11EdgeS001G002082P05AtanH4 = N3.frac (3318069214225506233586359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanH4_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 4 2 = q11EdgeS001G002082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH4 = N3.frac (3318069214225506233586359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9b99f4cfd7d58b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-719643301635999650625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-719643301635999650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH5) = N3.frac (-719643301635999650625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-719643301635999650625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318069214225506233586359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH5)) = N3.frac (3318069214225506233586359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318069214225506233586359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318069214225506233586359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH5)) = q11EdgeS001G002082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P05AtanDown ^ 2) 4 1 q11EdgeS001G002082P05AtanH5 q11EdgeS001G002082P05AtanH4 q11EdgeS001G002082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73870e3814145a6a : q11EdgeS001G002082P05AtanH3 = N3.frac (1002925177443809748234220202167223442596413537671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanH3_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 3 3 = q11EdgeS001G002082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH3 = N3.frac (1002925177443809748234220202167223442596413537671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_73870e3814145a6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P05AtanH4 = N3.frac (3318069214225506233586359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9b99f4cfd7d58b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-719643301635999650625 : Int) * (3318069214225506233586359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-265314031598001147259017189317304773862869375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH4) = N3.frac (-265314031598001147259017189317304773862869375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-265314031598001147259017189317304773862869375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002925177443809748234220202167223442596413537671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH4)) = N3.frac (1002925177443809748234220202167223442596413537671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002925177443809748234220202167223442596413537671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002925177443809748234220202167223442596413537671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH4)) = q11EdgeS001G002082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P05AtanDown ^ 2) 3 2 q11EdgeS001G002082P05AtanH4 q11EdgeS001G002082P05AtanH3 q11EdgeS001G002082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41602bee792c6610 : q11EdgeS001G002082P05AtanH2 = N3.frac (2122129132881545976271442144191851632897529873296837683766018579549211293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanH2_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 2 4 = q11EdgeS001G002082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH2 = N3.frac (2122129132881545976271442144191851632897529873296837683766018579549211293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41602bee792c6610
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P05AtanH3 = N3.frac (1002925177443809748234220202167223442596413537671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_73870e3814145a6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-719643301635999650625 : Int) * (1002925177443809748234220202167223442596413537671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-721748385989534051692532277894441291482338026328275044807776276194375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH3) = N3.frac (-721748385989534051692532277894441291482338026328275044807776276194375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-721748385989534051692532277894441291482338026328275044807776276194375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122129132881545976271442144191851632897529873296837683766018579549211293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH3)) = N3.frac (2122129132881545976271442144191851632897529873296837683766018579549211293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122129132881545976271442144191851632897529873296837683766018579549211293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122129132881545976271442144191851632897529873296837683766018579549211293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH3)) = q11EdgeS001G002082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P05AtanDown ^ 2) 2 3 q11EdgeS001G002082P05AtanH3 q11EdgeS001G002082P05AtanH2 q11EdgeS001G002082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f3f57d1df71a424 : q11EdgeS001G002082P05AtanH1 = N3.frac (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanH1_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 1 5 = q11EdgeS001G002082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH1 = N3.frac (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1f3f57d1df71a424
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P05AtanH2 = N3.frac (2122129132881545976271442144191851632897529873296837683766018579549211293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41602bee792c6610
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-719643301635999650625 : Int) * (2122129132881545976271442144191851632897529873296837683766018579549211293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-305435203136963355088209147419050766054307420852022555889772201201329511536311069068460901625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH2) = N3.frac (-305435203136963355088209147419050766054307420852022555889772201201329511536311069068460901625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-305435203136963355088209147419050766054307420852022555889772201201329511536311069068460901625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH2)) = N3.frac (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH2)) = q11EdgeS001G002082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P05AtanDown ^ 2) 1 4 q11EdgeS001G002082P05AtanH2 q11EdgeS001G002082P05AtanH1 q11EdgeS001G002082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_678ff36c6e5c0302 : q11EdgeS001G002082P05AtanH0 = N3.frac (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanH0_exact : hsum (-q11EdgeS001G002082P05AtanDown ^ 2) 0 6 = q11EdgeS001G002082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge8 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (-719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P05AtanH0 = N3.frac (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_678ff36c6e5c0302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P05AtanH1 = N3.frac (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1f3f57d1df71a424
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-719643301635999650625 : Int) * (641548545038675345655112995116553444672181797352530898292964291999173038360349357229388682506517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-153895371037134716306045373427708792435278364494845429041579429814418491067638658045295799913955122649696953761874375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH1) = N3.frac (-153895371037134716306045373427708792435278364494845429041579429814418491067638658045295799913955122649696953761874375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-153895371037134716306045373427708792435278364494845429041579429814418491067638658045295799913955122649696953761874375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH1)) = N3.frac (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P05AtanDown ^ 2)) * q11EdgeS001G002082P05AtanH1)) = q11EdgeS001G002082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P05AtanDown ^ 2) 0 5 q11EdgeS001G002082P05AtanH1 q11EdgeS001G002082P05AtanH0 q11EdgeS001G002082P05AtanH1_exact hBridge33
theorem q11EdgeS001G002082P05AtanP0_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f46e6aa780fceae8 : q11EdgeS001G002082P05AtanP1 = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanP1_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP1 = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f46e6aa780fceae8
  have hBridge2 : q11EdgeS001G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge10 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (719643301635999650625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05AtanP0 * (q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (719643301635999650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (719643301635999650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P05AtanP0 * (q11EdgeS001G002082P05AtanDown ^ 2)) = q11EdgeS001G002082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05AtanDown ^ 2) 0 q11EdgeS001G002082P05AtanP0 q11EdgeS001G002082P05AtanP1 q11EdgeS001G002082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_710e5fcfe59e6c2a : q11EdgeS001G002082P05AtanP2 = N3.frac (517886481589562377425738981845122062890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanP2_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP2 = N3.frac (517886481589562377425738981845122062890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_710e5fcfe59e6c2a
  have hBridge2 : q11EdgeS001G002082P05AtanP1 = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f46e6aa780fceae8
  have hBridge3 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge10 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (719643301635999650625 : Int) * (719643301635999650625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (517886481589562377425738981845122062890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05AtanP1 * (q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (517886481589562377425738981845122062890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517886481589562377425738981845122062890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (517886481589562377425738981845122062890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P05AtanP1 * (q11EdgeS001G002082P05AtanDown ^ 2)) = q11EdgeS001G002082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05AtanDown ^ 2) 1 q11EdgeS001G002082P05AtanP1 q11EdgeS001G002082P05AtanP2 q11EdgeS001G002082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e7134e031e0d5ff : q11EdgeS001G002082P05AtanP3 = N3.frac (372693537483764017790438849948817091422479826812041777587890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanP3_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP3 = N3.frac (372693537483764017790438849948817091422479826812041777587890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e7134e031e0d5ff
  have hBridge2 : q11EdgeS001G002082P05AtanP2 = N3.frac (517886481589562377425738981845122062890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_710e5fcfe59e6c2a
  have hBridge3 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge10 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (517886481589562377425738981845122062890625 : Int) * (719643301635999650625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (372693537483764017790438849948817091422479826812041777587890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05AtanP2 * (q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (372693537483764017790438849948817091422479826812041777587890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372693537483764017790438849948817091422479826812041777587890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (372693537483764017790438849948817091422479826812041777587890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P05AtanP2 * (q11EdgeS001G002082P05AtanDown ^ 2)) = q11EdgeS001G002082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05AtanDown ^ 2) 2 q11EdgeS001G002082P05AtanP2 q11EdgeS001G002082P05AtanP3 q11EdgeS001G002082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07994cd806213634 : q11EdgeS001G002082P05AtanP4 = N3.frac (268206407813216131297603397140475805749366637449651905496826505090755517730712890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanP4_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP4 = N3.frac (268206407813216131297603397140475805749366637449651905496826505090755517730712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07994cd806213634
  have hBridge2 : q11EdgeS001G002082P05AtanP3 = N3.frac (372693537483764017790438849948817091422479826812041777587890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e7134e031e0d5ff
  have hBridge3 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge10 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372693537483764017790438849948817091422479826812041777587890625 : Int) * (719643301635999650625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (268206407813216131297603397140475805749366637449651905496826505090755517730712890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05AtanP3 * (q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (268206407813216131297603397140475805749366637449651905496826505090755517730712890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268206407813216131297603397140475805749366637449651905496826505090755517730712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (268206407813216131297603397140475805749366637449651905496826505090755517730712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P05AtanP3 * (q11EdgeS001G002082P05AtanDown ^ 2)) = q11EdgeS001G002082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05AtanDown ^ 2) 3 q11EdgeS001G002082P05AtanP3 q11EdgeS001G002082P05AtanP4 q11EdgeS001G002082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2086866482e4eef : q11EdgeS001G002082P05AtanP5 = N3.frac (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanP5_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP5 = N3.frac (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2086866482e4eef
  have hBridge2 : q11EdgeS001G002082P05AtanP4 = N3.frac (268206407813216131297603397140475805749366637449651905496826505090755517730712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07994cd806213634
  have hBridge3 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge10 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268206407813216131297603397140475805749366637449651905496826505090755517730712890625 : Int) * (719643301635999650625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05AtanP4 * (q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P05AtanP4 * (q11EdgeS001G002082P05AtanDown ^ 2)) = q11EdgeS001G002082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05AtanDown ^ 2) 4 q11EdgeS001G002082P05AtanP4 q11EdgeS001G002082P05AtanP5 q11EdgeS001G002082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c232ad591c240b17 : q11EdgeS001G002082P05AtanP6 = N3.frac (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanP6_exact : (q11EdgeS001G002082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P05AtanP6 = N3.frac (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c232ad591c240b17
  have hBridge2 : q11EdgeS001G002082P05AtanP5 = N3.frac (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2086866482e4eef
  have hBridge3 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26826168225 : Int) * (26826168225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (719643301635999650625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P05AtanDown ^ 2) = (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanDown) := pow_two q11EdgeS001G002082P05AtanDown
  have hBridge10 : (q11EdgeS001G002082P05AtanDown ^ 2) = N3.frac (719643301635999650625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193012944838634229818048451869875858041264722136400266305685924071651779647654546886651344394683837890625 : Int) * (719643301635999650625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P05AtanP5 * (q11EdgeS001G002082P05AtanDown ^ 2)) = N3.frac (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P05AtanP5 * (q11EdgeS001G002082P05AtanDown ^ 2)) = q11EdgeS001G002082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P05AtanDown ^ 2) 5 q11EdgeS001G002082P05AtanP5 q11EdgeS001G002082P05AtanP6 q11EdgeS001G002082P05AtanP5_exact hBridge19
def q11EdgeS001G002082P05AtanSeries : QI := ⟨((20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Rat) / (1001 * 2 ^ 507)), ((20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G002082P05AtanShifted : QI := ⟨((20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Rat) / (1001 * 2 ^ 507)), ((20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G002082P05AtanPositive : QI := ⟨((60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G002082P05AtanValue : QI := ⟨((1673499012851 : Rat) / 1099511627776), ((1673499012853 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2bab46924cee17b7 : q11EdgeS001G002082P05AtanSeries.lo = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da65daf6c82fdcfc : q11EdgeS001G002082P05AtanSeries.hi = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanSeries_exact : atser q11EdgeS001G002082P05AtanRatio = q11EdgeS001G002082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P05AtanRatio q11EdgeS001G002082P05AtanDown q11EdgeS001G002082P05AtanUp q11EdgeS001G002082P05AtanH0 q11EdgeS001G002082P05AtanP6 q11EdgeS001G002082P05AtanSeries
    q11EdgeS001G002082P05AtanDown_exact q11EdgeS001G002082P05AtanUp_exact q11EdgeS001G002082P05AtanH0_exact q11EdgeS001G002082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05AtanDown = N3.frac (26826168225) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082P05AtanUp = N3.frac (53652336451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P05AtanH0 = N3.frac (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_678ff36c6e5c0302
  have hBridge7 : q11EdgeS001G002082P05AtanP6 = N3.frac (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c232ad591c240b17
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26826168225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26826168225 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (26826168225 : Int) * (194019191164794858841805064240080020038997676760358875750607610466308498398870615235004208304158909155245365782470114873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (5204791461065220580905391315961318405027522737157560212257672904334462472795246274303470800550308864131104823632202057618172510425 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanH0) = N3.frac (5204791461065220580905391315961318405027522737157560212257672904334462472795246274303470800550308864131104823632202057618172510425) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26826168225 : Int) * (138900472882161814961326784448021857649586312529453320013391166433732054388713544351736823736881060462163724958896636962890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) = N3.frac (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) / (13 : Rat)) = N3.frac (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5204791461065220580905391315961318405027522737157560212257672904334462472795246274303470800550308864131104823632202057618172510425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanH0) - ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) / (13 : Rat))) = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5204791461065220580905391315961318405027522737157560212257672904334462472795246274303470800550308864131104823632202057618172510425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3726167452068923449823874188800948121784805521572540029963990683480269405606479082115690604492744464774400333239992393553256988525390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (20449672044722359308026560800221526316327697612804244448158423861570260657100522031163223475660680082847426673995038494439962540514927101160470987888703725 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanH0) + ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) / (13 : Rat))) = N3.frac (20449672044722359308026560800221526316327697612804244448158423861570260657100522031163223475660680082847426673995038494439962540514927101160470987888703725) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53652336451 : Int) * 549755813888 - (26826168225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G002082P05AtanUp - q11EdgeS001G002082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((20449672044722359308026560800221526316327697612804244448158423861570260657100522031163223475660680082847426673995038494439962540514927101160470987888703725 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanH0) + ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P05AtanUp - q11EdgeS001G002082P05AtanDown)) = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P05AtanSeries.lo = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bab46924cee17b7
  have hBridge52 : q11EdgeS001G002082P05AtanSeries.hi = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da65daf6c82fdcfc
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanH0) - ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) / (13 : Rat))) = q11EdgeS001G002082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanH0) + ((q11EdgeS001G002082P05AtanDown * q11EdgeS001G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P05AtanUp - q11EdgeS001G002082P05AtanDown)) = q11EdgeS001G002082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_21919d679cff8341 : q11EdgeS001G002082P05AtanShifted.lo = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67944a503fc14b80 : q11EdgeS001G002082P05AtanShifted.hi = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanShifted_exact : atanS q11EdgeS001G002082P05AtanReduced = q11EdgeS001G002082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P05AtanReduced q11EdgeS001G002082P05AtanRatio q11EdgeS001G002082P05AtanIndex q11EdgeS001G002082P05AtanSeries q11EdgeS001G002082P05AtanShifted
    q11EdgeS001G002082P05AtanIndex_exact q11EdgeS001G002082P05AtanRatio_exact q11EdgeS001G002082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05AtanSeries.lo = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bab46924cee17b7
  have hBridge5 : q11EdgeS001G002082P05AtanSeries.hi = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da65daf6c82fdcfc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P05AtanSeries.lo) = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P05AtanSeries.hi) = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P05AtanShifted.lo = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21919d679cff8341
  have hBridge17 : q11EdgeS001G002082P05AtanShifted.hi = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67944a503fc14b80
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P05AtanSeries.lo) = q11EdgeS001G002082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P05AtanSeries.hi) = q11EdgeS001G002082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_74bf4102c828a5a6 : q11EdgeS001G002082P05AtanPositive.lo = N3.frac (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40c213f77b633a30 : q11EdgeS001G002082P05AtanPositive.hi = N3.frac (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P05AtanPositive_exact : atanP q11EdgeS001G002082P05AtanMagnitude = q11EdgeS001G002082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P05AtanMagnitude q11EdgeS001G002082P05AtanReduced q11EdgeS001G002082P05AtanShifted q11EdgeS001G002082P05AtanPositive
    q11EdgeS001G002082P05AtanReduced_exact q11EdgeS001G002082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05AtanMagnitude = N3.frac (956443675446176321917) (46671118862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt7 : (1 : Int) * 46671118862500000000 < (956443675446176321917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 909772556583676321916 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P05AtanShifted.lo = N3.frac (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21919d679cff8341
  have hBridge24 : q11EdgeS001G002082P05AtanShifted.hi = N3.frac (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67944a503fc14b80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (20449672045103813201931139440799282520798273720232753571792168505370311452582089061260707043255946978497640963928020276428796528493240507368352771774396653 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P05AtanShifted.hi) = N3.frac (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (20449672044722358734196773181607315043451072537458233693298373539399096042645956775201735012262901437031073582112390919182311221556098493958894754978547475 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P05AtanShifted.lo) = N3.frac (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P05AtanPositive.lo = N3.frac (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74bf4102c828a5a6
  have hBridge46 : q11EdgeS001G002082P05AtanPositive.hi = N3.frac (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c213f77b633a30
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P05AtanShifted.hi) = q11EdgeS001G002082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P05AtanShifted.lo) = q11EdgeS001G002082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P05AtanValue_exact : atanI q11EdgeS001G002082P05AtanArgument = q11EdgeS001G002082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P05AtanArgument q11EdgeS001G002082P05AtanMagnitude q11EdgeS001G002082P05AtanPositive q11EdgeS001G002082P05AtanValue
    q11EdgeS001G002082P05AtanMagnitude_exact q11EdgeS001G002082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05AtanArgument = N3.frac (956443675446176321917) (46671118862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt7 : (0 : Int) * 46671118862500000000 ≤ (956443675446176321917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956443675446176321917 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P05AtanPositive.lo = N3.frac (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74bf4102c828a5a6
  have hBridge10 : q11EdgeS001G002082P05AtanPositive.hi = N3.frac (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c213f77b633a30
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1673499012851 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30419496083173168246823205963796243726810042861851871325655244157814908738028009769484847461669003679912732831936757840348722870587920331419695584753331749133473697234944 rfl
  have hInt13 : (60879012574937109367113110370279401803406083179945187215520464145658887104437561263152829903728354127397648480522348718443547465019779754828383029095923697405202012077219 : Int) * 1099511627776 < ((1673499012851 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9578843742315577015422923022097637515485595420485871036072962134473054277121883167992610575662906248163897671135600937486072952195664610552739182299468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P05AtanPositive.lo) = N3.frac (1673499012851) 1099511627776 := root129_rdn_cert (1673499012851 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1673499012853 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30419556473480705093728416320884491623587087726239635521940713708169384046166701719657480254811660056974351524306212229697904277733011851026619119357703023354471207927807 rfl
  have hInt17 : (60879012574973487700188770238351391988662321261891574792517254509576070449914732976802205741657291681595626074303180684508346712023012910775191172714450651694226783568733 : Int) * 1099511627776 ≤ (1673499012853 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9578783352008040168517712665009389618708550556098106839787492584118578968983191217819977782520249871102278978766146548136891545050573090945815647695096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G002082P05AtanPositive.hi) = N3.frac (1673499012853) 1099511627776 := root129_rup_cert (1673499012853 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P05AtanValue.lo = N3.frac (1673499012851) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082P05AtanValue.hi = N3.frac (1673499012853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673499012851 : Int) * 1099511627776 = (1673499012851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P05AtanPositive.lo) = q11EdgeS001G002082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673499012853 : Int) * 1099511627776 = (1673499012853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P05AtanPositive.hi) = q11EdgeS001G002082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P05 : EV := ⟨⟨((-420313506423 : Rat) / 549755813888), ((-840627012843 : Rat) / 1099511627776)⟩, ⟨((935896881393 : Rat) / 2199023255552), ((935896881395 : Rat) / 2199023255552)⟩, ⟨((1673499012851 : Rat) / 1099511627776), ((1673499012853 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082P05AtU_exact : edge q11EdgeS001G002082P05U q11EdgeS001G002082Y = q11EdgeS001G002082P05 := by
  refine q11Edge082_exact q11EdgeS001G002082P05U q11EdgeS001G002082Y q11EdgeS001G002082P05LogArgument q11EdgeS001G002082P05AtanArgument q11EdgeS001G002082P05LogValue q11EdgeS001G002082P05AtanValue q11EdgeS001G002082P05
    q11EdgeS001G002082P05LogArgument_exact q11EdgeS001G002082P05AtanArgument_exact q11EdgeS001G002082P05LogValue_exact q11EdgeS001G002082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P05U = N3.frac (956443675446176321917) (625664577208177602500) := rfl
  have hBridge5 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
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
  have hInt17 : 0 < (625664577208177602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625664577208177602499 rfl
  have hInt18 : (0 : Int) * 625664577208177602500 ≤ (956443675446176321917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956443675446176321917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P05LogValue.lo = N3.frac (935896881393) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082P05LogValue.hi = N3.frac (935896881395) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935896881393 : Int) * (2199023255552 : Int) = (935896881393 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) = N3.frac (935896881393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935896881395 : Int) * (2199023255552 : Int) = (935896881395 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) = N3.frac (935896881395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P05AtanValue.lo = N3.frac (1673499012851) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082P05AtanValue.hi = N3.frac (1673499012853) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935896881393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263126374159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263126374159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956443675446176321917 : Int) * (-1263126374159 : Int) * (1375850955455892370686560174080000 : Int) = (-1208109231853636074063618974142803 : Int) * 625664577208177602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1208109231853636074063618974142803) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1673499012851 : Int) * (4299534235799663658395500544 : Int) = (488150445906533975012421875 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.lo) = N3.frac (488150445906533975012421875) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1208109231853636074063618974142803 : Int) * 4299534235799663658395500544 + (488150445906533975012421875 : Int) * 1375850955455892370686560174080000) * (1375850955455892370686560174080000 : Int) = (-1051901089163545202059643974142803 : Int) * 1375850955455892370686560174080000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.lo)) = N3.frac (-1051901089163545202059643974142803) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935896881395 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263126374157 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263126374157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956443675446176321917 : Int) * (-1263126374157 : Int) * (1375850955455892370686560174080000 : Int) = (-1208109231851723186712726621498969 : Int) * 625664577208177602500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208109231851723186712726621498969) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1673499012853 : Int) * (4299534235799663658395500544 : Int) = (488150445907117363998203125 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.hi) = N3.frac (488150445907117363998203125) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208109231851723186712726621498969 : Int) * 4299534235799663658395500544 + (488150445907117363998203125 : Int) * 1375850955455892370686560174080000) * (1375850955455892370686560174080000 : Int) = (-1051901089161445630233301621498969 : Int) * 1375850955455892370686560174080000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.hi)) = N3.frac (-1051901089161445630233301621498969) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375850955455892370686560174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-840627012846 : Int) * 1375850955455892370686560174080000 ≤ (-1051901089163545202059643974142803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644910283970439447117175426383872 rfl
  have hInt80 : (-1051901089163545202059643974142803 : Int) * 1099511627776 < ((-840627012846 : Int)+1) * 1375850955455892370686560174080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730940671485452923569384747696127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.lo))) = N3.frac (-840627012846) 1099511627776 := root129_rdn_cert (-840627012846 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375850955455892370686560174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-840627012843 : Int)-1) * 1375850955455892370686560174080000 < (-1051901089161445630233301621498969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201712009472964057415393587757055 rfl
  have hInt84 : (-1051901089161445630233301621498969 : Int) * 1099511627776 ≤ (-840627012843 : Int) * 1375850955455892370686560174080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174138945982928313271166586322944 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.hi))) = N3.frac (-840627012843) 1099511627776 := root129_rup_cert (-840627012843 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P05.g.lo = N3.frac (-420313506423) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-840627012846 : Int) * 549755813888 = (-420313506423 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.lo))) = q11EdgeS001G002082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P05.g.hi = N3.frac (-840627012843) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-840627012843 : Int) * 1099511627776 = (-840627012843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P05AtanValue.hi))) = q11EdgeS001G002082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P05.l.lo = N3.frac (935896881393) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935896881393 : Int) * 2199023255552 = (935896881393 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.lo) = q11EdgeS001G002082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P05.l.hi = N3.frac (935896881395) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935896881395 : Int) * 2199023255552 = (935896881395 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P05LogValue.hi) = q11EdgeS001G002082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P05.a.lo = N3.frac (1673499012851) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1673499012851 : Int) * 1099511627776 = (1673499012851 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082P05AtanValue.lo = q11EdgeS001G002082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P05.a.hi = N3.frac (1673499012853) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1673499012853 : Int) * 1099511627776 = (1673499012853 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082P05AtanValue.hi = q11EdgeS001G002082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P05_exact : edge (q11EdgeS001G002082X - pinnedEdge 5) q11EdgeS001G002082Y = q11EdgeS001G002082P05 := by
  rw [q11EdgeS001G002082P05U_exact]
  exact q11EdgeS001G002082P05AtU_exact

end Li2Lean.P0.Q11Data
end
