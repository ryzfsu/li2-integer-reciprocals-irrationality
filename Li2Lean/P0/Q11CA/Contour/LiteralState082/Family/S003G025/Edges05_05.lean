/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082P05U : Rat := ((3764715123542088728293 : Rat) / 2562217007859843222500)
def q11EdgeS003G025082P05LogArgument : Rat := ((14988760488721034003899475339420321978693849 : Rat) / 6564955995366247905825700482279184506250000)
def q11EdgeS003G025082P05AtanArgument : Rat := ((3764715123542088728293 : Rat) / 903150334825000000000)
theorem q11EdgeS003G025082P05U_exact : q11EdgeS003G025082X - pinnedEdge 5 = q11EdgeS003G025082P05U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (28 : Int) * 5124434015719686445000) * (2562217007859843222500 : Int) = (3764715123542088728293 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 5) = N3.frac (3764715123542088728293) (2562217007859843222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P05U = N3.frac (3764715123542088728293) (2562217007859843222500) := rfl
  have hInt9 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3764715123542088728293 : Int) * 2562217007859843222500 = (3764715123542088728293 : Int) * 2562217007859843222500 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 5) = q11EdgeS003G025082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P05LogArgument_exact : q11EdgeS003G025082P05U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P05LogArgument := by
  have hBridge1 : q11EdgeS003G025082P05U = N3.frac (3764715123542088728293) (2562217007859843222500) := rfl
  have hInt2 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3764715123542088728293 : Int) * (3764715123542088728293 : Int) * (6564955995366247905825700482279184506250000 : Int) = (14173079961426524396118850339420321978693849 : Int) * 2562217007859843222500 * 2562217007859843222500 := rfl
  have hBridge6 : (q11EdgeS003G025082P05U * q11EdgeS003G025082P05U) = N3.frac (14173079961426524396118850339420321978693849) (6564955995366247905825700482279184506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05U ^ 2) = (q11EdgeS003G025082P05U * q11EdgeS003G025082P05U) := pow_two q11EdgeS003G025082P05U
  have hBridge8 : (q11EdgeS003G025082P05U ^ 2) = N3.frac (14173079961426524396118850339420321978693849) (6564955995366247905825700482279184506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14173079961426524396118850339420321978693849 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 6564955995366247905825700482279184506250000) * (6564955995366247905825700482279184506250000 : Int) = (14988760488721034003899475339420321978693849 : Int) * 6564955995366247905825700482279184506250000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P05U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (14988760488721034003899475339420321978693849) (6564955995366247905825700482279184506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P05LogArgument = N3.frac (14988760488721034003899475339420321978693849) (6564955995366247905825700482279184506250000) := rfl
  have hInt23 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14988760488721034003899475339420321978693849 : Int) * 6564955995366247905825700482279184506250000 = (14988760488721034003899475339420321978693849 : Int) * 6564955995366247905825700482279184506250000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P05U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P05AtanArgument_exact : q11EdgeS003G025082P05U / q11EdgeS003G025082Y = q11EdgeS003G025082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P05U = N3.frac (3764715123542088728293) (2562217007859843222500) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3764715123542088728293 : Int) * 1024886803143937289 * (903150334825000000000 : Int) = (3764715123542088728293 : Int) * 2562217007859843222500 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P05U / q11EdgeS003G025082Y) = N3.frac (3764715123542088728293) (903150334825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P05AtanArgument = N3.frac (3764715123542088728293) (903150334825000000000) := rfl
  have hInt10 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3764715123542088728293 : Int) * 903150334825000000000 = (3764715123542088728293 : Int) * 903150334825000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P05U / q11EdgeS003G025082Y) = q11EdgeS003G025082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P05LogK : Int := 1
def q11EdgeS003G025082P05LogDown : Rat := ((1255173412809 : Rat) / 1099511627776)
def q11EdgeS003G025082P05LogUp : Rat := ((627586706405 : Rat) / 549755813888)
def q11EdgeS003G025082P05LogY : Rat := ((155661785033 : Rat) / 2354685040585)
theorem q11EdgeS003G025082P05LogK_exact : logRed q11EdgeS003G025082P05LogArgument = q11EdgeS003G025082P05LogK := by
  have hBridge1 : q11EdgeS003G025082P05LogArgument = N3.frac (14988760488721034003899475339420321978693849) (6564955995366247905825700482279184506250000) := rfl
  have hInt2 : (6564955995366247905825700482279184506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1370116708972565375486143163155098983108649 : Int) * 14988760488721034003899475339420321978693849 + (-3128178042149815667664096452888501068152428 : Int) * 6564955995366247905825700482279184506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P05LogArgument.num = (14988760488721034003899475339420321978693849 : Int) ∧ q11EdgeS003G025082P05LogArgument.den = (6564955995366247905825700482279184506250000 : Nat) := N3.canonical hInt2 (1370116708972565375486143163155098983108649) (-3128178042149815667664096452888501068152428) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14988760488721034003899475339420321978693849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14988760488721034003899475339420321978693849 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14988760488721034003899475339420321978693849 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6564955995366247905825700482279184506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6564955995366247905825700482279184506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6564955995366247905825700482279184506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13129911990732495811651400964558369012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14988760488721034003899475339420321978693849 : Int) * 1 * (13129911990732495811651400964558369012500000 : Int) = (14988760488721034003899475339420321978693849 : Int) * 6564955995366247905825700482279184506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P05LogArgument / pow2z (1 : Int)) = N3.frac (14988760488721034003899475339420321978693849) (13129911990732495811651400964558369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13129911990732495811651400964558369012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13129911990732495811651400964558369012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14988760488721034003899475339420321978693849 : Int) * 3 ≤ (4 : Int) * 13129911990732495811651400964558369012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7553366496766881234907177839972510113918453 rfl
  have hBridge42 : (q11EdgeS003G025082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13129911990732495811651400964558369012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13129911990732495811651400964558369012499999 rfl
  have hInt45 : (2 : Int) * 13129911990732495811651400964558369012500000 ≤ (14988760488721034003899475339420321978693849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18706457484698110388395624089144227911081547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14988760488721034003899475339420321978693849 : Int) - (Nat.log2 6564955995366247905825700482279184506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G025082P05LogDown_exact : rdn (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK) = q11EdgeS003G025082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogArgument = N3.frac (14988760488721034003899475339420321978693849) (6564955995366247905825700482279184506250000) := rfl
  have hInt10 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13129911990732495811651400964558369012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14988760488721034003899475339420321978693849 : Int) * 1 * (13129911990732495811651400964558369012500000 : Int) = (14988760488721034003899475339420321978693849 : Int) * 6564955995366247905825700482279184506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK) = N3.frac (14988760488721034003899475339420321978693849) (13129911990732495811651400964558369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13129911990732495811651400964558369012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1255173412809 : Int) * 13129911990732495811651400964558369012500000 ≤ (14988760488721034003899475339420321978693849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8739438308571447027605832145286923236249824 rfl
  have hInt18 : (14988760488721034003899475339420321978693849 : Int) * 1099511627776 < ((1255173412809 : Int)+1) * 13129911990732495811651400964558369012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4390473682161048784045568819271445776250175 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK)) = N3.frac (1255173412809) 1099511627776 := root129_rdn_cert (1255173412809 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P05LogDown = N3.frac (1255173412809) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1255173412809 : Int) * 1099511627776 = (1255173412809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK)) = q11EdgeS003G025082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P05LogUp_exact : rup (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK) = q11EdgeS003G025082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogArgument = N3.frac (14988760488721034003899475339420321978693849) (6564955995366247905825700482279184506250000) := rfl
  have hInt10 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13129911990732495811651400964558369012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14988760488721034003899475339420321978693849 : Int) * 1 * (13129911990732495811651400964558369012500000 : Int) = (14988760488721034003899475339420321978693849 : Int) * 6564955995366247905825700482279184506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK) = N3.frac (14988760488721034003899475339420321978693849) (13129911990732495811651400964558369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13129911990732495811651400964558369012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1255173412810 : Int)-1) * 13129911990732495811651400964558369012500000 < (14988760488721034003899475339420321978693849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8739438308571447027605832145286923236249823 rfl
  have hInt18 : (14988760488721034003899475339420321978693849 : Int) * 1099511627776 ≤ (1255173412810 : Int) * 13129911990732495811651400964558369012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4390473682161048784045568819271445776250176 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK)) = N3.frac (1255173412810) 1099511627776 := root129_rup_cert (1255173412810 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P05LogUp = N3.frac (627586706405) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1255173412810 : Int) * 549755813888 = (627586706405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P05LogArgument / pow2z q11EdgeS003G025082P05LogK)) = q11EdgeS003G025082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P05LogY_exact : logCoordinate q11EdgeS003G025082P05LogDown = q11EdgeS003G025082P05LogY := by
  have hBridge1 : q11EdgeS003G025082P05LogDown = N3.frac (1255173412809) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1255173412809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (155661785033 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P05LogDown - (1 : Rat)) = N3.frac (155661785033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1255173412809 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2354685040585 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P05LogDown + (1 : Rat)) = N3.frac (2354685040585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155661785033 : Int) * 1099511627776 * (2354685040585 : Int) = (155661785033 : Int) * 1099511627776 * (2354685040585 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P05LogDown - (1 : Rat)) / (q11EdgeS003G025082P05LogDown + (1 : Rat))) = N3.frac (155661785033) (2354685040585) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P05LogDown = ((q11EdgeS003G025082P05LogDown - (1 : Rat)) / (q11EdgeS003G025082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P05LogDown = N3.frac (155661785033) (2354685040585) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt23 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155661785033 : Int) * 2354685040585 = (155661785033 : Int) * 2354685040585 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P05LogDown = q11EdgeS003G025082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P05LogH0 : Rat := ((3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612 : Rat) / 3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125)
def q11EdgeS003G025082P05LogH1 : Rat := ((218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983 : Rat) / 654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125)
def q11EdgeS003G025082P05LogH2 : Rat := ((23698363089887859684659602200159167813321496137989047673764294555707399739872 : Rat) / 118121834430645312298311173748012962785299131337501731542642429198266779953125)
def q11EdgeS003G025082P05LogH3 : Rat := ((3053834006054946964382524849260135423050659853407823 : Rat) / 21304165807128279475095927514332469816446581419783125)
def q11EdgeS003G025082P05LogH4 : Rat := ((61208033365779553193864276 : Rat) / 548909622395123526617080275)
def q11EdgeS003G025082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P05LogP1 : Rat := ((24230591319659902811089 : Rat) / 5544541640354783097142225)
def q11EdgeS003G025082P05LogP2 : Rat := ((587121555700377830412949112392865164421365921 : Rat) / 30741942001628108910672334075515829460961877950625)
def q11EdgeS003G025082P05LogP3 : Rat := ((14226302471138793187681685170444234007540615872853641358361005497969 : Rat) / 170449977533398719045182068900451605750792397312412311028344053677152640625)
def q11EdgeS003G025082P05LogP4 : Rat := ((344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241 : Rat) / 945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625)
def q11EdgeS003G025082P05LogP5 : Rat := ((8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449 : Rat) / 5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625)
def q11EdgeS003G025082P05LogP6 : Rat := ((202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961 : Rat) / 29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625)
theorem q11EdgeS003G025082P05LogH6_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 6 0 = q11EdgeS003G025082P05LogH6 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P05LogH5_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 5 1 = q11EdgeS003G025082P05LogH5 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24230591319659902811089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5544541640354783097142225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH6)) = q11EdgeS003G025082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 5 0 q11EdgeS003G025082P05LogH6 q11EdgeS003G025082P05LogH5 q11EdgeS003G025082P05LogH6_exact hBridge32
theorem q11EdgeS003G025082P05LogH4_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 4 2 = q11EdgeS003G025082P05LogH4 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH4 = N3.frac (61208033365779553193864276) (548909622395123526617080275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60989958043902614068564475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24230591319659902811089 : Int) * (1 : Int) * (60989958043902614068564475 : Int) = (24230591319659902811089 : Int) * 5544541640354783097142225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH5) = N3.frac (24230591319659902811089) (60989958043902614068564475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60989958043902614068564475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (548909622395123526617080275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60989958043902614068564475 + (24230591319659902811089 : Int) * 9) * (548909622395123526617080275 : Int) = (61208033365779553193864276 : Int) * 9 * 60989958043902614068564475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH5)) = N3.frac (61208033365779553193864276) (548909622395123526617080275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (548909622395123526617080275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (548909622395123526617080275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61208033365779553193864276 : Int) * 548909622395123526617080275 = (61208033365779553193864276 : Int) * 548909622395123526617080275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH5)) = q11EdgeS003G025082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 4 1 q11EdgeS003G025082P05LogH5 q11EdgeS003G025082P05LogH4 q11EdgeS003G025082P05LogH5_exact hBridge32
theorem q11EdgeS003G025082P05LogH3_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 3 3 = q11EdgeS003G025082P05LogH3 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH3 = N3.frac (3053834006054946964382524849260135423050659853407823) (21304165807128279475095927514332469816446581419783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P05LogH4 = N3.frac (61208033365779553193864276) (548909622395123526617080275) := rfl
  have hInt19 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (548909622395123526617080275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3043452258161182782156561073476067116635225917111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24230591319659902811089 : Int) * (61208033365779553193864276 : Int) * (3043452258161182782156561073476067116635225917111875 : Int) = (1483106841966311746566253683438329487919133756564 : Int) * 5544541640354783097142225 * 548909622395123526617080275 := rfl
  have hBridge23 : ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH4) = N3.frac (1483106841966311746566253683438329487919133756564) (3043452258161182782156561073476067116635225917111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3043452258161182782156561073476067116635225917111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21304165807128279475095927514332469816446581419783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3043452258161182782156561073476067116635225917111875 + (1483106841966311746566253683438329487919133756564 : Int) * 7) * (21304165807128279475095927514332469816446581419783125 : Int) = (3053834006054946964382524849260135423050659853407823 : Int) * 7 * 3043452258161182782156561073476067116635225917111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH4)) = N3.frac (3053834006054946964382524849260135423050659853407823) (21304165807128279475095927514332469816446581419783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21304165807128279475095927514332469816446581419783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21304165807128279475095927514332469816446581419783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3053834006054946964382524849260135423050659853407823 : Int) * 21304165807128279475095927514332469816446581419783125 = (3053834006054946964382524849260135423050659853407823 : Int) * 21304165807128279475095927514332469816446581419783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH4)) = q11EdgeS003G025082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 3 2 q11EdgeS003G025082P05LogH4 q11EdgeS003G025082P05LogH3 q11EdgeS003G025082P05LogH4_exact hBridge32
theorem q11EdgeS003G025082P05LogH2_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 2 4 = q11EdgeS003G025082P05LogH2 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH2 = N3.frac (23698363089887859684659602200159167813321496137989047673764294555707399739872) (118121834430645312298311173748012962785299131337501731542642429198266779953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P05LogH3 = N3.frac (3053834006054946964382524849260135423050659853407823) (21304165807128279475095927514332469816446581419783125) := rfl
  have hInt19 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21304165807128279475095927514332469816446581419783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24230591319659902811089 : Int) * (3053834006054946964382524849260135423050659853407823 : Int) * (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) = (73996203758797224997367450556575256261669870488701365235808716054043749247 : Int) * 5544541640354783097142225 * 21304165807128279475095927514332469816446581419783125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH3) = N3.frac (73996203758797224997367450556575256261669870488701365235808716054043749247) (118121834430645312298311173748012962785299131337501731542642429198266779953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118121834430645312298311173748012962785299131337501731542642429198266779953125 + (73996203758797224997367450556575256261669870488701365235808716054043749247 : Int) * 5) * (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) = (23698363089887859684659602200159167813321496137989047673764294555707399739872 : Int) * 5 * 118121834430645312298311173748012962785299131337501731542642429198266779953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH3)) = N3.frac (23698363089887859684659602200159167813321496137989047673764294555707399739872) (118121834430645312298311173748012962785299131337501731542642429198266779953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23698363089887859684659602200159167813321496137989047673764294555707399739872 : Int) * 118121834430645312298311173748012962785299131337501731542642429198266779953125 = (23698363089887859684659602200159167813321496137989047673764294555707399739872 : Int) * 118121834430645312298311173748012962785299131337501731542642429198266779953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH3)) = q11EdgeS003G025082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 2 3 q11EdgeS003G025082P05LogH3 q11EdgeS003G025082P05LogH2 q11EdgeS003G025082P05LogH3_exact hBridge32
theorem q11EdgeS003G025082P05LogH1_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 1 5 = q11EdgeS003G025082P05LogH1 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH1 = N3.frac (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983) (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P05LogH2 = N3.frac (23698363089887859684659602200159167813321496137989047673764294555707399739872) (118121834430645312298311173748012962785299131337501731542642429198266779953125) := rfl
  have hInt19 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118121834430645312298311173748012962785299131337501731542642429198266779953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24230591319659902811089 : Int) * (23698363089887859684659602200159167813321496137989047673764294555707399739872 : Int) * (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) = (574225350975985405979827833136850496617693580960495189164560489317093776212713672768468160157040608 : Int) * 5544541640354783097142225 * 118121834430645312298311173748012962785299131337501731542642429198266779953125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH2) = N3.frac (574225350975985405979827833136850496617693580960495189164560489317093776212713672768468160157040608) (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 + (574225350975985405979827833136850496617693580960495189164560489317093776212713672768468160157040608 : Int) * 3) * (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) = (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983 : Int) * 3 * 654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH2)) = N3.frac (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983) (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983 : Int) * 654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 = (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983 : Int) * 654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH2)) = q11EdgeS003G025082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 1 4 q11EdgeS003G025082P05LogH2 q11EdgeS003G025082P05LogH1 q11EdgeS003G025082P05LogH2_exact hBridge32
theorem q11EdgeS003G025082P05LogH0_exact : hsum (q11EdgeS003G025082P05LogY ^ 2) 0 6 = q11EdgeS003G025082P05LogH0 := by
  have hBridge1 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt2 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge6 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge8 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P05LogH0 = N3.frac (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612) (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P05LogH1 = N3.frac (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983) (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125) := rfl
  have hInt19 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24230591319659902811089 : Int) * (218884701896244737528718447176722948848788979172971348399081283767510236990224528786672033195809774983 : Int) * (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) = (5303705757773493205948508390463387421403077711923724757704109969209817701642154065195634727614073437981437167463986247186487 : Int) * 5544541640354783097142225 * 654931429635806256368215858030758295056513856776032559629750169834579429642035445341710695106958203125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH1) = N3.frac (5303705757773493205948508390463387421403077711923724757704109969209817701642154065195634727614073437981437167463986247186487) (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 + (5303705757773493205948508390463387421403077711923724757704109969209817701642154065195634727614073437981437167463986247186487 : Int) * 1) * (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) = (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612 : Int) * 1 * 3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH1)) = N3.frac (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612) (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612 : Int) * 3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 = (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612 : Int) * 3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P05LogY ^ 2) * q11EdgeS003G025082P05LogH1)) = q11EdgeS003G025082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 0 5 q11EdgeS003G025082P05LogH1 q11EdgeS003G025082P05LogH0 q11EdgeS003G025082P05LogH1_exact hBridge32
theorem q11EdgeS003G025082P05LogP0_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P05LogP0 := by
  have hBridge1 : q11EdgeS003G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P05LogP1_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P05LogP1 := by
  have hBridge1 : q11EdgeS003G025082P05LogP1 = N3.frac (24230591319659902811089) (5544541640354783097142225) := rfl
  have hBridge2 : q11EdgeS003G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt4 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge8 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge10 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24230591319659902811089 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 1 * 5544541640354783097142225 := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogP0 * (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24230591319659902811089 : Int) * 5544541640354783097142225 = (24230591319659902811089 : Int) * 5544541640354783097142225 := rfl
  have hBridge19 : (q11EdgeS003G025082P05LogP0 * (q11EdgeS003G025082P05LogY ^ 2)) = q11EdgeS003G025082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 0 q11EdgeS003G025082P05LogP0 q11EdgeS003G025082P05LogP1 q11EdgeS003G025082P05LogP0_exact hBridge19
theorem q11EdgeS003G025082P05LogP2_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P05LogP2 := by
  have hBridge1 : q11EdgeS003G025082P05LogP2 = N3.frac (587121555700377830412949112392865164421365921) (30741942001628108910672334075515829460961877950625) := rfl
  have hBridge2 : q11EdgeS003G025082P05LogP1 = N3.frac (24230591319659902811089) (5544541640354783097142225) := rfl
  have hBridge3 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt4 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge8 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge10 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge9.trans hBridge8
  have hInt11 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30741942001628108910672334075515829460961877950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24230591319659902811089 : Int) * (24230591319659902811089 : Int) * (30741942001628108910672334075515829460961877950625 : Int) = (587121555700377830412949112392865164421365921 : Int) * 5544541640354783097142225 * 5544541640354783097142225 := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogP1 * (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (587121555700377830412949112392865164421365921) (30741942001628108910672334075515829460961877950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30741942001628108910672334075515829460961877950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30741942001628108910672334075515829460961877950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (587121555700377830412949112392865164421365921 : Int) * 30741942001628108910672334075515829460961877950625 = (587121555700377830412949112392865164421365921 : Int) * 30741942001628108910672334075515829460961877950625 := rfl
  have hBridge19 : (q11EdgeS003G025082P05LogP1 * (q11EdgeS003G025082P05LogY ^ 2)) = q11EdgeS003G025082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 1 q11EdgeS003G025082P05LogP1 q11EdgeS003G025082P05LogP2 q11EdgeS003G025082P05LogP1_exact hBridge19
theorem q11EdgeS003G025082P05LogP3_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P05LogP3 := by
  have hBridge1 : q11EdgeS003G025082P05LogP3 = N3.frac (14226302471138793187681685170444234007540615872853641358361005497969) (170449977533398719045182068900451605750792397312412311028344053677152640625) := rfl
  have hBridge2 : q11EdgeS003G025082P05LogP2 = N3.frac (587121555700377830412949112392865164421365921) (30741942001628108910672334075515829460961877950625) := rfl
  have hBridge3 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt4 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge8 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge10 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge9.trans hBridge8
  have hInt11 : (30741942001628108910672334075515829460961877950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170449977533398719045182068900451605750792397312412311028344053677152640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (587121555700377830412949112392865164421365921 : Int) * (24230591319659902811089 : Int) * (170449977533398719045182068900451605750792397312412311028344053677152640625 : Int) = (14226302471138793187681685170444234007540615872853641358361005497969 : Int) * 30741942001628108910672334075515829460961877950625 * 5544541640354783097142225 := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogP2 * (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (14226302471138793187681685170444234007540615872853641358361005497969) (170449977533398719045182068900451605750792397312412311028344053677152640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170449977533398719045182068900451605750792397312412311028344053677152640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170449977533398719045182068900451605750792397312412311028344053677152640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14226302471138793187681685170444234007540615872853641358361005497969 : Int) * 170449977533398719045182068900451605750792397312412311028344053677152640625 = (14226302471138793187681685170444234007540615872853641358361005497969 : Int) * 170449977533398719045182068900451605750792397312412311028344053677152640625 := rfl
  have hBridge19 : (q11EdgeS003G025082P05LogP2 * (q11EdgeS003G025082P05LogY ^ 2)) = q11EdgeS003G025082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 2 q11EdgeS003G025082P05LogP2 q11EdgeS003G025082P05LogP3 q11EdgeS003G025082P05LogP2_exact hBridge19
theorem q11EdgeS003G025082P05LogP4_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P05LogP4 := by
  have hBridge1 : q11EdgeS003G025082P05LogP4 = N3.frac (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241) (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625) := rfl
  have hBridge2 : q11EdgeS003G025082P05LogP3 = N3.frac (14226302471138793187681685170444234007540615872853641358361005497969) (170449977533398719045182068900451605750792397312412311028344053677152640625) := rfl
  have hBridge3 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt4 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge8 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge10 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge9.trans hBridge8
  have hInt11 : (170449977533398719045182068900451605750792397312412311028344053677152640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14226302471138793187681685170444234007540615872853641358361005497969 : Int) * (24230591319659902811089 : Int) * (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 : Int) = (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241 : Int) * 170449977533398719045182068900451605750792397312412311028344053677152640625 * 5544541640354783097142225 := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogP3 * (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241) (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241 : Int) * 945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 = (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241 : Int) * 945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 := rfl
  have hBridge19 : (q11EdgeS003G025082P05LogP3 * (q11EdgeS003G025082P05LogY ^ 2)) = q11EdgeS003G025082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 3 q11EdgeS003G025082P05LogP3 q11EdgeS003G025082P05LogP4 q11EdgeS003G025082P05LogP3_exact hBridge19
theorem q11EdgeS003G025082P05LogP5_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P05LogP5 := by
  have hBridge1 : q11EdgeS003G025082P05LogP5 = N3.frac (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449) (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625) := rfl
  have hBridge2 : q11EdgeS003G025082P05LogP4 = N3.frac (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241) (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625) := rfl
  have hBridge3 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt4 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge8 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge10 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge9.trans hBridge8
  have hInt11 : (945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344711721168031867249683055341887239127615061629168434493279999223851183492901327380178241 : Int) * (24230591319659902811089 : Int) * (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 : Int) = (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449 : Int) * 945066998031466459405794888933273153039702535030350013895743390814688931662388810016898549937890625 * 5544541640354783097142225 := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogP4 * (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449) (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449 : Int) * 5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 = (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449 : Int) * 5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 := rfl
  have hBridge19 : (q11EdgeS003G025082P05LogP4 * (q11EdgeS003G025082P05LogY ^ 2)) = q11EdgeS003G025082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 4 q11EdgeS003G025082P05LogP4 q11EdgeS003G025082P05LogP5 q11EdgeS003G025082P05LogP4_exact hBridge19
theorem q11EdgeS003G025082P05LogP6_exact : (q11EdgeS003G025082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P05LogP6 := by
  have hBridge1 : q11EdgeS003G025082P05LogP6 = N3.frac (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961) (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625) := rfl
  have hBridge2 : q11EdgeS003G025082P05LogP5 = N3.frac (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449) (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625) := rfl
  have hBridge3 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hInt4 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge8 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge10 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge9.trans hBridge8
  have hInt11 : (5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8352568838719137736709642421988129036746868392556148997199074743029356047258770135505289038861968984053771314449 : Int) * (24230591319659902811089 : Int) * (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 : Int) = (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961 : Int) * 5239963323510557611007308146704346186154230132350249719347418109095452711286067975034165907527877122464552389849682119140625 * 5544541640354783097142225 := rfl
  have hBridge15 : (q11EdgeS003G025082P05LogP5 * (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961) (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961 : Int) * 29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 = (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961 : Int) * 29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 := rfl
  have hBridge19 : (q11EdgeS003G025082P05LogP5 * (q11EdgeS003G025082P05LogY ^ 2)) = q11EdgeS003G025082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05LogY ^ 2) 5 q11EdgeS003G025082P05LogP5 q11EdgeS003G025082P05LogP6 q11EdgeS003G025082P05LogP5_exact hBridge19
def q11EdgeS003G025082P05LogPositive : QI := ⟨((907707118091 : Rat) / 1099511627776), ((907707118093 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P05LogPositive_exact : logPos q11EdgeS003G025082P05LogArgument q11EdgeS003G025082P05LogK = q11EdgeS003G025082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P05LogArgument q11EdgeS003G025082P05LogK q11EdgeS003G025082P05LogDown q11EdgeS003G025082P05LogUp q11EdgeS003G025082P05LogY q11EdgeS003G025082P05LogH0 q11EdgeS003G025082P05LogP6 q11EdgeS003G025082P05LogPositive
    q11EdgeS003G025082P05LogDown_exact q11EdgeS003G025082P05LogUp_exact q11EdgeS003G025082P05LogY_exact q11EdgeS003G025082P05LogH0_exact q11EdgeS003G025082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P05LogDown = N3.frac (1255173412809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082P05LogUp = N3.frac (627586706405) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082P05LogY = N3.frac (155661785033) (2354685040585) := rfl
  have hBridge7 : q11EdgeS003G025082P05LogH0 = N3.frac (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612) (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125) := rfl
  have hBridge8 : q11EdgeS003G025082P05LogP6 = N3.frac (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961) (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1255173412809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255173412808 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2354685040585 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2354685040584 rfl
  have hInt15 : (0 : Int) * 2354685040585 ≤ (155661785033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155661785033 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155661785033 : Int) * (3636598288950589917634013054056575294426284559430646780265464859572358546622887260763872608644432919305916243333293694811639612 : Int) * (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) = (566079381106002346917282915989670432101162990154980451981836377644568008393212184902820153379406654617186169834850082493623752709411527196 : Int) * 2354685040585 * 3631294583192816424428064545666111907004881481718723055507760749603148728921245106698676973916818845867934806165829708564453125 := rfl
  have hBridge21 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0) = N3.frac (566079381106002346917282915989670432101162990154980451981836377644568008393212184902820153379406654617186169834850082493623752709411527196) (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (566079381106002346917282915989670432101162990154980451981836377644568008393212184902820153379406654617186169834850082493623752709411527196 : Int) * (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) = (1132158762212004693834565831979340864202325980309960903963672755289136016786424369805640306758813309234372339669700164987247505418823054392 : Int) * 1 * 8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) = N3.frac (1132158762212004693834565831979340864202325980309960903963672755289136016786424369805640306758813309234372339669700164987247505418823054392) (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (68411123273624536353608732349890000408509453335039496753123726418229124457608838980893114099245408285432377698619928944661862161318343786957115759129927978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155661785033 : Int) * (202387682000329733578767112552416568342492474008643432343567781268803268211143401755226434208663500988433032939129771773367845663124961 : Int) * (68411123273624536353608732349890000408509453335039496753123726418229124457608838980893114099245408285432377698619928944661862161318343786957115759129927978515625 : Int) = (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * 2354685040585 * 29053194841136128070675684688829859328253933115407632555651800197096772374409456961540632107954505245541880255024650343670778878465604955410400390625 := rfl
  have hBridge31 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) = N3.frac (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713) (68411123273624536353608732349890000408509453335039496753123726418229124457608838980893114099245408285432377698619928944661862161318343786957115759129927978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2354685040585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (155661785033 : Int) * (155661785033 : Int) * (5544541640354783097142225 : Int) = (24230591319659902811089 : Int) * 2354685040585 * 2354685040585 := rfl
  have hBridge36 : (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) = N3.frac (24230591319659902811089) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082P05LogY ^ 2) = (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogY) := pow_two q11EdgeS003G025082P05LogY
  have hBridge38 : (q11EdgeS003G025082P05LogY ^ 2) = N3.frac (24230591319659902811089) (5544541640354783097142225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5544541640354783097142225 - (24230591319659902811089 : Int) * 1) * (5544541640354783097142225 : Int) = (5520311049035123194331136 : Int) * 1 * 5544541640354783097142225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2)) = N3.frac (5520311049035123194331136) (5544541640354783097142225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (68411123273624536353608732349890000408509453335039496753123726418229124457608838980893114099245408285432377698619928944661862161318343786957115759129927978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5544541640354783097142225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68112155013074868742244533478126734068600372019121447077825268107908989903075917832530744054509397539312661445440030594603338666608809871547087559065600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5520311049035123194331136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * 5544541640354783097142225 * (68112155013074868742244533478126734068600372019121447077825268107908989903075917832530744054509397539312661445440030594603338666608809871547087559065600000000000 : Int) = (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * 68411123273624536353608732349890000408509453335039496753123726418229124457608838980893114099245408285432377698619928944661862161318343786957115759129927978515625 * (5520311049035123194331136 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))) = N3.frac (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713) (68112155013074868742244533478126734068600372019121447077825268107908989903075917832530744054509397539312661445440030594603338666608809871547087559065600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (68112155013074868742244533478126734068600372019121447077825268107908989903075917832530744054509397539312661445440030594603338666608809871547087559065600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * (34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 : Int) = (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * 1 * 68112155013074868742244533478126734068600372019121447077825268107908989903075917832530744054509397539312661445440030594603338666608809871547087559065600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2)))) = N3.frac (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713) (34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G025082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G025082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((627586706405 : Int) * 1099511627776 - (1255173412809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G025082P05LogUp - q11EdgeS003G025082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1255173412809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1255173412809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1255173412809 : Int) = (1 : Int) * 1099511627776 * (1255173412809 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082P05LogUp - q11EdgeS003G025082P05LogDown) / q11EdgeS003G025082P05LogDown) = N3.frac (1) (1255173412809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7866953904010147339729243616723637784923342968208527137488818466463488333805268509657300938295835415790612396948323533676685615993317540163688613072076800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1132158762212004693834565831979340864202325980309960903963672755289136016786424369805640306758813309234372339669700164987247505418823054392 : Int) * 34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 - (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * 8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125) * (7866953904010147339729243616723637784923342968208527137488818466463488333805268509657300938295835415790612396948323533676685615993317540163688613072076800000000000 : Int) = (1041644754050135759908514675142667074668156616872115913110706583810500786584544214441623212801426260407346323667894858873040383454624016437559779745056079975678849 : Int) * 8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 * 34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) = N3.frac (1041644754050135759908514675142667074668156616872115913110706583810500786584544214441623212801426260407346323667894858873040383454624016437559779745056079975678849) (7866953904010147339729243616723637784923342968208527137488818466463488333805268509657300938295835415790612396948323533676685615993317540163688613072076800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7866953904010147339729243616723637784923342968208527137488818466463488333805268509657300938295835415790612396948323533676685615993317540163688613072076800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1041644754050135759908514675142667074668156616872115913110706583810500786584544214441623212801426260407346323667894858873040383454624016437559779745056079975678849 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7866953904010147339729243616723637784923342968208527137488818466463488333805268509657300938295835415790612396948323533676685615993317540163688613072076800000000000) * (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 : Int) = (63423844455174062673599413289649493931629959245267772718496956128423926315490294568936962707591429796229323863896945588494288062021186671220397598880539022595571129870969 : Int) * 7866953904010147339729243616723637784923342968208527137488818466463488333805268509657300938295835415790612396948323533676685615993317540163688613072076800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogK : Rat) * L2.lo)) = N3.frac (63423844455174062673599413289649493931629959245267772718496956128423926315490294568936962707591429796229323863896945588494288062021186671220397598880539022595571129870969) (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1132158762212004693834565831979340864202325980309960903963672755289136016786424369805640306758813309234372339669700164987247505418823054392 : Int) * 34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 + (31504027848862490423456208047304383805996616608553793749411727368129218325450846659158412086028095357094645792887026707876336786047679014198508713 : Int) * 8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125) * (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 : Int) = (208328950810030062953876169922648542287254894299486856709515947132642602960517658028097914218516558318746013729589967319879339452192611061030986754552127937340851 : Int) * 8550555033001467601234851750124808301604941097573966333512666828461760287403713197335506845693129570496630928606720835551288028728955078125 * 34056077506537434371122266739063367034300186009560723538912634053954494951537958916265372027254698769656330722720015297301669333304404935773543779532800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) = N3.frac (208328950810030062953876169922648542287254894299486856709515947132642602960517658028097914218516558318746013729589967319879339452192611061030986754552127937340851) (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1255173412809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((208328950810030062953876169922648542287254894299486856709515947132642602960517658028097914218516558318746013729589967319879339452192611061030986754552127937340851 : Int) * 1255173412809 + (1 : Int) * 1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000) * (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 : Int) = (208328950811283587578239331661479296675980463684401204274779700701698754267781224617401056923379093870467352949461491375484177061476692595804479507919167937340851 : Int) * 1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 * 1255173412809 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogUp - q11EdgeS003G025082P05LogDown) / q11EdgeS003G025082P05LogDown)) = N3.frac (208328950811283587578239331661479296675980463684401204274779700701698754267781224617401056923379093870467352949461491375484177061476692595804479507919167937340851) (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((208328950811283587578239331661479296675980463684401204274779700701698754267781224617401056923379093870467352949461491375484177061476692595804479507919167937340851 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000) * (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 : Int) = (63423844455235412068038367753211403658695144256660485082248081740398550455059149325888579505924188365122368219538629508613146599615989113360429858749026105126714631951751 : Int) * 1573390780802029467945848723344727556984668593641705427497763693292697666761053701931460187659167083158122479389664706735337123198663508032737722614415360000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogUp - q11EdgeS003G025082P05LogDown) / q11EdgeS003G025082P05LogDown)) + ((q11EdgeS003G025082P05LogK : Rat) * L2.hi)) = N3.frac (63423844455235412068038367753211403658695144256660485082248081740398550455059149325888579505924188365122368219538629508613146599615989113360429858749026105126714631951751) (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (907707118091 : Int) * 76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 ≤ (63423844455174062673599413289649493931629959245267772718496956128423926315490294568936962707591429796229323863896945588494288062021186671220397598880539022595571129870969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42606435919001147495935313322393911538143570949402066530322701158920490046385191287505603472871974768809419130621710572962500142392193118129565631432457532820622036434944 rfl
  have hInt114 : (63423844455174062673599413289649493931629959245267772718496956128423926315490294568936962707591429796229323863896945588494288062021186671220397598880539022595571129870969 : Int) * 1099511627776 < ((907707118091 : Int)+1) * 76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34219285799847947618608081372172863705248450224509331296716541677637013213431884002116476002673292963520780058326761435598882826292548485031455980599542467179377963565055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogK : Rat) * L2.lo))) = N3.frac (907707118091) 1099511627776 := root129_rdn_cert (907707118091 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((907707118093 : Int)-1) * 76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 < (63423844455235412068038367753211403658695144256660485082248081740398550455059149325888579505924188365122368219538629508613146599615989113360429858749026105126714631951751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33235086742798756875888161584436591429749825627251407677746603625497891434561153607720420985330144952236155949244144630337242248234378496120615819647303720306481903435775 rfl
  have hInt118 : (63423844455235412068038367753211403658695144256660485082248081740398550455059149325888579505924188365122368219538629508613146599615989113360429858749026105126714631951751 : Int) * 1099511627776 ≤ (907707118093 : Int) * 76825721718849095114543394694566775243392021173911397827039242836557503259817075289622079475545267732330199188948472008561382968684741603161021612032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43590634976050338238655233110130183813642195546659990149292639211059611825255921681901658490215122780094043239704327378224140720450363107040405792384696279693518096564224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogUp - q11EdgeS003G025082P05LogDown) / q11EdgeS003G025082P05LogDown)) + ((q11EdgeS003G025082P05LogK : Rat) * L2.hi))) = N3.frac (907707118093) 1099511627776 := root129_rup_cert (907707118093 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082P05LogPositive.lo = N3.frac (907707118091) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G025082P05LogPositive.hi = N3.frac (907707118093) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (907707118091 : Int) * 1099511627776 = (907707118091 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogK : Rat) * L2.lo))) = q11EdgeS003G025082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (907707118093 : Int) * 1099511627776 = (907707118093 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P05LogY * q11EdgeS003G025082P05LogP6) / ((1 : Rat) - (q11EdgeS003G025082P05LogY ^ 2))))) + ((q11EdgeS003G025082P05LogUp - q11EdgeS003G025082P05LogDown) / q11EdgeS003G025082P05LogDown)) + ((q11EdgeS003G025082P05LogK : Rat) * L2.hi))) = q11EdgeS003G025082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082P05LogValue : QI := ⟨((907707118091 : Rat) / 1099511627776), ((907707118093 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P05LogValue_exact : logI q11EdgeS003G025082P05LogArgument = q11EdgeS003G025082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P05LogArgument q11EdgeS003G025082P05LogK q11EdgeS003G025082P05LogPositive q11EdgeS003G025082P05LogValue q11EdgeS003G025082P05LogK_exact q11EdgeS003G025082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P05LogArgument = N3.frac (14988760488721034003899475339420321978693849) (6564955995366247905825700482279184506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6564955995366247905825700482279184506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6564955995366247905825700482279184506249999 rfl
  have hInt7 : (0 : Int) * 6564955995366247905825700482279184506250000 < (14988760488721034003899475339420321978693849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14988760488721034003899475339420321978693848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P05LogPositive.lo = N3.frac (907707118091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P05LogPositive.hi = N3.frac (907707118093) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P05LogValue.lo = N3.frac (907707118091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P05LogValue.hi = N3.frac (907707118093) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (907707118091 : Int) * 1099511627776 = (907707118091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P05LogPositive.lo = q11EdgeS003G025082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (907707118093 : Int) * 1099511627776 = (907707118093 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P05LogPositive.hi = q11EdgeS003G025082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P05AtanMagnitude : Rat := ((3764715123542088728293 : Rat) / 903150334825000000000)
def q11EdgeS003G025082P05AtanReduced : Rat := ((903150334825000000000 : Rat) / 3764715123542088728293)
def q11EdgeS003G025082P05AtanRatio : Rat := ((-152113784242088728293 : Rat) / 15962010828993354913172)
def q11EdgeS003G025082P05AtanDown : Rat := ((-5239028977 : Rat) / 549755813888)
def q11EdgeS003G025082P05AtanUp : Rat := ((-10478057953 : Rat) / 1099511627776)
def q11EdgeS003G025082P05AtanIndex : Nat := 1
theorem q11EdgeS003G025082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P05AtanArgument = q11EdgeS003G025082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P05AtanArgument = N3.frac (3764715123542088728293) (903150334825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt5 : (0 : Int) * 903150334825000000000 ≤ (3764715123542088728293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3764715123542088728293 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P05AtanMagnitude = N3.frac (3764715123542088728293) (903150334825000000000) := rfl
  have hInt8 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3764715123542088728293 : Int) * 903150334825000000000 = (3764715123542088728293 : Int) * 903150334825000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P05AtanArgument = q11EdgeS003G025082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P05AtanMagnitude = q11EdgeS003G025082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P05AtanMagnitude = N3.frac (3764715123542088728293) (903150334825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt5 : (1 : Int) * 903150334825000000000 < (3764715123542088728293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2861564788717088728292 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 903150334825000000000 * (3764715123542088728293 : Int) = (903150334825000000000 : Int) * 1 * (3764715123542088728293 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P05AtanMagnitude) = N3.frac (903150334825000000000) (3764715123542088728293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P05AtanReduced = N3.frac (903150334825000000000) (3764715123542088728293) := rfl
  have hInt14 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (903150334825000000000 : Int) * 3764715123542088728293 = (903150334825000000000 : Int) * 3764715123542088728293 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P05AtanMagnitude) = q11EdgeS003G025082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P05AtanIndex_exact : atIdx q11EdgeS003G025082P05AtanReduced = q11EdgeS003G025082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P05AtanReduced = N3.frac (903150334825000000000) (3764715123542088728293) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3764715123542088728293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3764715123542088728292 rfl
  have hInt12 : (1 : Int) * 3764715123542088728293 ≤ (903150334825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3460487555057911271707 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3764715123542088728293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3764715123542088728292 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (903150334825000000000 : Int) * 8 < (3 : Int) * 3764715123542088728293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4068942692026266184878 rfl
  have hBridge25 : q11EdgeS003G025082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P05AtanIndex]
theorem q11EdgeS003G025082P05AtanRatio_exact : (q11EdgeS003G025082P05AtanReduced - (q11EdgeS003G025082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P05AtanReduced * ((q11EdgeS003G025082P05AtanIndex : Rat) / 4)) = q11EdgeS003G025082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P05AtanReduced = N3.frac (903150334825000000000) (3764715123542088728293) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15058860494168354913172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((903150334825000000000 : Int) * 4 - (1 : Int) * 3764715123542088728293) * (15058860494168354913172 : Int) = (-152113784242088728293 : Int) * 3764715123542088728293 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P05AtanReduced - ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-152113784242088728293) (15058860494168354913172) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (903150334825000000000 : Int) * (1 : Int) * (3764715123542088728293 : Int) = (225787583706250000000 : Int) * 3764715123542088728293 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P05AtanReduced * ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (225787583706250000000) (3764715123542088728293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3764715123542088728293 + (225787583706250000000 : Int) * 1) * (3764715123542088728293 : Int) = (3990502707248338728293 : Int) * 1 * 3764715123542088728293 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P05AtanReduced * ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3990502707248338728293) (3764715123542088728293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15058860494168354913172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3764715123542088728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15962010828993354913172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3990502707248338728293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-152113784242088728293 : Int) * 3764715123542088728293 * (15962010828993354913172 : Int) = (-152113784242088728293 : Int) * 15058860494168354913172 * (3990502707248338728293 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P05AtanReduced - ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P05AtanReduced * ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-152113784242088728293) (15962010828993354913172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P05AtanRatio = N3.frac (-152113784242088728293) (15962010828993354913172) := rfl
  have hInt35 : (15962010828993354913172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15962010828993354913172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-152113784242088728293 : Int) * 15962010828993354913172 = (-152113784242088728293 : Int) * 15962010828993354913172 := rfl
  have hBridge38 : ((q11EdgeS003G025082P05AtanReduced - ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P05AtanReduced * ((q11EdgeS003G025082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P05AtanDown_exact : rdn q11EdgeS003G025082P05AtanRatio = q11EdgeS003G025082P05AtanDown := by
  have hBridge1 : q11EdgeS003G025082P05AtanRatio = N3.frac (-152113784242088728293) (15962010828993354913172) := rfl
  have hInt2 : 0 < (15962010828993354913172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-10478057954 : Int) * 15962010828993354913172 ≤ (-152113784242088728293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9381720165448638103720 rfl
  have hInt4 : (-152113784242088728293 : Int) * 1099511627776 < ((-10478057954 : Int)+1) * 15962010828993354913172 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6580290663544716809451 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P05AtanRatio) = N3.frac (-10478057954) 1099511627776 := root129_rdn_cert (-10478057954 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-10478057954 : Int) * 549755813888 = (-5239028977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P05AtanRatio) = q11EdgeS003G025082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P05AtanUp_exact : rup q11EdgeS003G025082P05AtanRatio = q11EdgeS003G025082P05AtanUp := by
  have hBridge1 : q11EdgeS003G025082P05AtanRatio = N3.frac (-152113784242088728293) (15962010828993354913172) := rfl
  have hInt2 : 0 < (15962010828993354913172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-10478057953 : Int)-1) * 15962010828993354913172 < (-152113784242088728293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9381720165448638103719 rfl
  have hInt4 : (-152113784242088728293 : Int) * 1099511627776 ≤ (-10478057953 : Int) * 15962010828993354913172 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6580290663544716809452 rfl
  have hBridge5 : (rup q11EdgeS003G025082P05AtanRatio) = N3.frac (-10478057953) 1099511627776 := root129_rup_cert (-10478057953 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P05AtanUp = N3.frac (-10478057953) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-10478057953 : Int) * 1099511627776 = (-10478057953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P05AtanRatio) = q11EdgeS003G025082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P05AtanH0 : Rat := ((1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G025082P05AtanH1 : Rat := ((1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G025082P05AtanH2 : Rat := ((2732914274282010653076492864361921019471217981565929201457785827866195891 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G025082P05AtanH3 : Rat := ((9042402676865797209946349245431829388938933728895 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G025082P05AtanH4 : Rat := ((3324298977118633619443223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G025082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P05AtanP1 : Rat := ((27447424621845666529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G025082P05AtanP2 : Rat := ((753361118371899730260175572896270907841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G025082P05AtanP3 : Rat := ((20677822509542068372943524331321045338622861248938577353889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G025082P05AtanP4 : Rat := ((567552974674559517283718010314441649017069718473748342892284460346130315281281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G025082P05AtanP5 : Rat := ((15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G025082P05AtanP6 : Rat := ((427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G025082P05AtanH6_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 6 0 = q11EdgeS003G025082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P05AtanH5_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 5 1 = q11EdgeS003G025082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-27447424621845666529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH6)) = q11EdgeS003G025082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P05AtanDown ^ 2) 5 0 q11EdgeS003G025082P05AtanH6 q11EdgeS003G025082P05AtanH5 q11EdgeS003G025082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46179b5543450779 : q11EdgeS003G025082P05AtanH4 = N3.frac (3324298977118633619443223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanH4_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 4 2 = q11EdgeS003G025082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH4 = N3.frac (3324298977118633619443223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46179b5543450779
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27447424621845666529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-27447424621845666529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH5) = N3.frac (-27447424621845666529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-27447424621845666529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324298977118633619443223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH5)) = N3.frac (3324298977118633619443223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324298977118633619443223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324298977118633619443223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH5)) = q11EdgeS003G025082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P05AtanDown ^ 2) 4 1 q11EdgeS003G025082P05AtanH5 q11EdgeS003G025082P05AtanH4 q11EdgeS003G025082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0d76e1644af72d3 : q11EdgeS003G025082P05AtanH3 = N3.frac (9042402676865797209946349245431829388938933728895) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanH3_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 3 3 = q11EdgeS003G025082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH3 = N3.frac (9042402676865797209946349245431829388938933728895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0d76e1644af72d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P05AtanH4 = N3.frac (3324298977118633619443223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46179b5543450779
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27447424621845666529 : Int) * (3324298977118633619443223 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-91243445594942348421522428595970740306982967 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH4) = N3.frac (-91243445594942348421522428595970740306982967) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-91243445594942348421522428595970740306982967 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042402676865797209946349245431829388938933728895 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH4)) = N3.frac (9042402676865797209946349245431829388938933728895) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042402676865797209946349245431829388938933728895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042402676865797209946349245431829388938933728895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH4)) = q11EdgeS003G025082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P05AtanDown ^ 2) 3 2 q11EdgeS003G025082P05AtanH4 q11EdgeS003G025082P05AtanH3 q11EdgeS003G025082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c493ea7201ed93a9 : q11EdgeS003G025082P05AtanH2 = N3.frac (2732914274282010653076492864361921019471217981565929201457785827866195891) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanH2_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 2 4 = q11EdgeS003G025082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH2 = N3.frac (2732914274282010653076492864361921019471217981565929201457785827866195891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c493ea7201ed93a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P05AtanH3 = N3.frac (9042402676865797209946349245431829388938933728895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0d76e1644af72d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27447424621845666529 : Int) * (9042402676865797209946349245431829388938933728895 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-35455809410521349534091419956211939884234282708774877314752951665065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH3) = N3.frac (-35455809410521349534091419956211939884234282708774877314752951665065) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-35455809410521349534091419956211939884234282708774877314752951665065 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732914274282010653076492864361921019471217981565929201457785827866195891 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH3)) = N3.frac (2732914274282010653076492864361921019471217981565929201457785827866195891) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732914274282010653076492864361921019471217981565929201457785827866195891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732914274282010653076492864361921019471217981565929201457785827866195891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH3)) = q11EdgeS003G025082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P05AtanDown ^ 2) 2 3 q11EdgeS003G025082P05AtanH3 q11EdgeS003G025082P05AtanH2 q11EdgeS003G025082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4e55238f45bf7d29 : q11EdgeS003G025082P05AtanH1 = N3.frac (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanH1_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 1 5 = q11EdgeS003G025082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH1 = N3.frac (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e55238f45bf7d29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P05AtanH2 = N3.frac (2732914274282010653076492864361921019471217981565929201457785827866195891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c493ea7201ed93a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-27447424621845666529 : Int) * (2732914274282010653076492864361921019471217981565929201457785827866195891 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-75011458541321540425022641557746425336789942376398975624708545156376040473319429666576032339 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH2) = N3.frac (-75011458541321540425022641557746425336789942376398975624708545156376040473319429666576032339) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-75011458541321540425022641557746425336789942376398975624708545156376040473319429666576032339 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH2)) = N3.frac (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH2)) = q11EdgeS003G025082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P05AtanDown ^ 2) 1 4 q11EdgeS003G025082P05AtanH2 q11EdgeS003G025082P05AtanH1 q11EdgeS003G025082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43cdea2920efdfca : q11EdgeS003G025082P05AtanH0 = N3.frac (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanH0_exact : hsum (-q11EdgeS003G025082P05AtanDown ^ 2) 0 6 = q11EdgeS003G025082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge8 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (-27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P05AtanH0 = N3.frac (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43cdea2920efdfca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P05AtanH1 = N3.frac (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e55238f45bf7d29
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-27447424621845666529 : Int) * (1376635382787357755003241311413036389939687609232809956654304452746508681591580160077320706563501 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-37785095900821657318071622683437326773171608959936241065131517570904939558370371265631291414642005820897504408758029 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH1) = N3.frac (-37785095900821657318071622683437326773171608959936241065131517570904939558370371265631291414642005820897504408758029) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-37785095900821657318071622683437326773171608959936241065131517570904939558370371265631291414642005820897504408758029 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH1)) = N3.frac (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P05AtanDown ^ 2)) * q11EdgeS003G025082P05AtanH1)) = q11EdgeS003G025082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P05AtanDown ^ 2) 0 5 q11EdgeS003G025082P05AtanH1 q11EdgeS003G025082P05AtanH0 q11EdgeS003G025082P05AtanH1_exact hBridge33
theorem q11EdgeS003G025082P05AtanP0_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0aaee1889f8d2f6e : q11EdgeS003G025082P05AtanP1 = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanP1_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP1 = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0aaee1889f8d2f6e
  have hBridge2 : q11EdgeS003G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge10 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27447424621845666529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05AtanP0 * (q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27447424621845666529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (27447424621845666529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P05AtanP0 * (q11EdgeS003G025082P05AtanDown ^ 2)) = q11EdgeS003G025082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05AtanDown ^ 2) 0 q11EdgeS003G025082P05AtanP0 q11EdgeS003G025082P05AtanP1 q11EdgeS003G025082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_166449c000f21dac : q11EdgeS003G025082P05AtanP2 = N3.frac (753361118371899730260175572896270907841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanP2_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP2 = N3.frac (753361118371899730260175572896270907841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_166449c000f21dac
  have hBridge2 : q11EdgeS003G025082P05AtanP1 = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0aaee1889f8d2f6e
  have hBridge3 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge10 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27447424621845666529 : Int) * (27447424621845666529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (753361118371899730260175572896270907841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05AtanP1 * (q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (753361118371899730260175572896270907841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (753361118371899730260175572896270907841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (753361118371899730260175572896270907841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P05AtanP1 * (q11EdgeS003G025082P05AtanDown ^ 2)) = q11EdgeS003G025082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05AtanDown ^ 2) 1 q11EdgeS003G025082P05AtanP1 q11EdgeS003G025082P05AtanP2 q11EdgeS003G025082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_debfb69676dbad69 : q11EdgeS003G025082P05AtanP3 = N3.frac (20677822509542068372943524331321045338622861248938577353889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanP3_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP3 = N3.frac (20677822509542068372943524331321045338622861248938577353889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_debfb69676dbad69
  have hBridge2 : q11EdgeS003G025082P05AtanP2 = N3.frac (753361118371899730260175572896270907841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_166449c000f21dac
  have hBridge3 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge10 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (753361118371899730260175572896270907841 : Int) * (27447424621845666529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (20677822509542068372943524331321045338622861248938577353889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05AtanP2 * (q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (20677822509542068372943524331321045338622861248938577353889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20677822509542068372943524331321045338622861248938577353889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (20677822509542068372943524331321045338622861248938577353889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P05AtanP2 * (q11EdgeS003G025082P05AtanDown ^ 2)) = q11EdgeS003G025082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05AtanDown ^ 2) 2 q11EdgeS003G025082P05AtanP2 q11EdgeS003G025082P05AtanP3 q11EdgeS003G025082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22e1a2dd798e6524 : q11EdgeS003G025082P05AtanP4 = N3.frac (567552974674559517283718010314441649017069718473748342892284460346130315281281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanP4_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP4 = N3.frac (567552974674559517283718010314441649017069718473748342892284460346130315281281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_22e1a2dd798e6524
  have hBridge2 : q11EdgeS003G025082P05AtanP3 = N3.frac (20677822509542068372943524331321045338622861248938577353889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_debfb69676dbad69
  have hBridge3 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge10 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20677822509542068372943524331321045338622861248938577353889 : Int) * (27447424621845666529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (567552974674559517283718010314441649017069718473748342892284460346130315281281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05AtanP3 * (q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (567552974674559517283718010314441649017069718473748342892284460346130315281281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (567552974674559517283718010314441649017069718473748342892284460346130315281281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (567552974674559517283718010314441649017069718473748342892284460346130315281281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P05AtanP3 * (q11EdgeS003G025082P05AtanDown ^ 2)) = q11EdgeS003G025082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05AtanDown ^ 2) 3 q11EdgeS003G025082P05AtanP3 q11EdgeS003G025082P05AtanP4 q11EdgeS003G025082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec1a123d4bac7250 : q11EdgeS003G025082P05AtanP5 = N3.frac (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanP5_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP5 = N3.frac (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec1a123d4bac7250
  have hBridge2 : q11EdgeS003G025082P05AtanP4 = N3.frac (567552974674559517283718010314441649017069718473748342892284460346130315281281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_22e1a2dd798e6524
  have hBridge3 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge10 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (567552974674559517283718010314441649017069718473748342892284460346130315281281 : Int) * (27447424621845666529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05AtanP4 * (q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P05AtanP4 * (q11EdgeS003G025082P05AtanDown ^ 2)) = q11EdgeS003G025082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05AtanDown ^ 2) 4 q11EdgeS003G025082P05AtanP4 q11EdgeS003G025082P05AtanP5 q11EdgeS003G025082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a87caa6b56b8bb2a : q11EdgeS003G025082P05AtanP6 = N3.frac (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanP6_exact : (q11EdgeS003G025082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P05AtanP6 = N3.frac (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a87caa6b56b8bb2a
  have hBridge2 : q11EdgeS003G025082P05AtanP5 = N3.frac (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec1a123d4bac7250
  have hBridge3 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5239028977 : Int) * (-5239028977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27447424621845666529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P05AtanDown ^ 2) = (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanDown) := pow_two q11EdgeS003G025082P05AtanDown
  have hBridge10 : (q11EdgeS003G025082P05AtanDown ^ 2) = N3.frac (27447424621845666529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15577867491284254911139656410310974987096359908007200419432340786593295418187474822125097561943649 : Int) * (27447424621845666529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P05AtanP5 * (q11EdgeS003G025082P05AtanDown ^ 2)) = N3.frac (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P05AtanP5 * (q11EdgeS003G025082P05AtanDown ^ 2)) = q11EdgeS003G025082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P05AtanDown ^ 2) 5 q11EdgeS003G025082P05AtanP5 q11EdgeS003G025082P05AtanP6 q11EdgeS003G025082P05AtanP5_exact hBridge19
def q11EdgeS003G025082P05AtanSeries : QI := ⟨((-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243 : Rat) / (495 * 2 ^ 507)), ((-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS003G025082P05AtanShifted : QI := ⟨((4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517 : Rat) / (47206878662109375 * 2 ^ 507)), ((4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539 : Rat) / (47206878662109375 * 2 ^ 507))⟩
def q11EdgeS003G025082P05AtanPositive : QI := ⟨((26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741 : Rat) / (47206878662109375 * 2 ^ 507)), ((26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443 : Rat) / (47206878662109375 * 2 ^ 507))⟩
def q11EdgeS003G025082P05AtanValue : QI := ⟨((367057419573 : Rat) / 274877906944), ((734114839147 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_67d3a6b2f8eafcbc : q11EdgeS003G025082P05AtanSeries.lo = N3.frac (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7996e9cb71c2d27 : q11EdgeS003G025082P05AtanSeries.hi = N3.frac (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanSeries_exact : atser q11EdgeS003G025082P05AtanRatio = q11EdgeS003G025082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P05AtanRatio q11EdgeS003G025082P05AtanDown q11EdgeS003G025082P05AtanUp q11EdgeS003G025082P05AtanH0 q11EdgeS003G025082P05AtanP6 q11EdgeS003G025082P05AtanSeries
    q11EdgeS003G025082P05AtanDown_exact q11EdgeS003G025082P05AtanUp_exact q11EdgeS003G025082P05AtanH0_exact q11EdgeS003G025082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P05AtanDown = N3.frac (-5239028977) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P05AtanUp = N3.frac (-10478057953) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P05AtanH0 = N3.frac (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43cdea2920efdfca
  have hBridge7 : q11EdgeS003G025082P05AtanP6 = N3.frac (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a87caa6b56b8bb2a
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5239028977 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5239028976 rfl
  have hBridge11 : q11EdgeS003G025082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-5239028977 : Int) * (1248217771205876279787681918749866248018152968479385414199536803528933560781473261798338323663339485494933077228511172851 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-6539449072953942062484624979989508888241372223882067812142520573666038782841929183312201608121840357096225578275948885134644703427 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanH0) = N3.frac (-6539449072953942062484624979989508888241372223882067812142520573666038782841929183312201608121840357096225578275948885134644703427) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082P05AtanDown) = N3.frac (5239028977) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5239028977) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5239028977 : Int) * (427572343736124642288231066128904609798104068266457726309547965835312015158028869497584203667820607836177277143424321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2240063898597361442631802141520934468001145333309558185281257064782605657249176481500395074513181846891486023863359802725549617 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) = N3.frac (2240063898597361442631802141520934468001145333309558185281257064782605657249176481500395074513181846891486023863359802725549617) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2240063898597361442631802141520934468001145333309558185281257064782605657249176481500395074513181846891486023863359802725549617 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (172312607584412418663984780116994959077011179485350629637019774214046589019167421653876544193321680530114309527950754055811509 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) / (13 : Rat)) = N3.frac (172312607584412418663984780116994959077011179485350629637019774214046589019167421653876544193321680530114309527950754055811509) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt33 : ((-6539449072953942062484624979989508888241372223882067812142520573666038782841929183312201608121840357096225578275948885134644703427 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (172312607584412418663984780116994959077011179485350629637019774214046589019167421653876544193321680530114309527950754055811509 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanH0) - (((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) / (13 : Rat))) = N3.frac (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt38 : ((-6539449072953942062484624979989508888241372223882067812142520573666038782841929183312201608121840357096225578275948885134644703427 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (172312607584412418663984780116994959077011179485350629637019774214046589019167421653876544193321680530114309527950754055811509 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (-1976427207587242835977630806528454264014063084316284977202958385280679524204153970438960106999355472253596951802352378223203206259822312282540451719619333 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanH0) + (((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) / (13 : Rat))) = N3.frac (-1976427207587242835977630806528454264014063084316284977202958385280679524204153970438960106999355472253596951802352378223203206259822312282540451719619333) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10478057953 : Int) * 549755813888 - (-5239028977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G025082P05AtanUp - q11EdgeS003G025082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt48 : ((-1976427207587242835977630806528454264014063084316284977202958385280679524204153970438960106999355472253596951802352378223203206259822312282540451719619333 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 507 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973 : Int) * ((495 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanH0) + (((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P05AtanUp - q11EdgeS003G025082P05AtanDown)) = N3.frac (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082P05AtanSeries.lo = N3.frac (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67d3a6b2f8eafcbc
  have hBridge53 : q11EdgeS003G025082P05AtanSeries.hi = N3.frac (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7996e9cb71c2d27
  have hInt54 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt56 : (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanH0) - (((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) / (13 : Rat))) = q11EdgeS003G025082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt60 : (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082P05AtanDown * q11EdgeS003G025082P05AtanH0) + (((-q11EdgeS003G025082P05AtanDown) * q11EdgeS003G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P05AtanUp - q11EdgeS003G025082P05AtanDown)) = q11EdgeS003G025082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_be298da8c06451fe : q11EdgeS003G025082P05AtanShifted.lo = N3.frac (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c82934b995f138b0 : q11EdgeS003G025082P05AtanShifted.hi = N3.frac (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanShifted_exact : atanS q11EdgeS003G025082P05AtanReduced = q11EdgeS003G025082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P05AtanReduced q11EdgeS003G025082P05AtanRatio q11EdgeS003G025082P05AtanIndex q11EdgeS003G025082P05AtanSeries q11EdgeS003G025082P05AtanShifted
    q11EdgeS003G025082P05AtanIndex_exact q11EdgeS003G025082P05AtanRatio_exact q11EdgeS003G025082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P05AtanSeries.lo = N3.frac (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67d3a6b2f8eafcbc
  have hBridge9 : q11EdgeS003G025082P05AtanSeries.hi = N3.frac (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7996e9cb71c2d27
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt12 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt13 : ((244978663126864154172 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (-1976427207587242835977630977117935772582357561661217293027967871521747214701277311088536578905478601229344389140131129611666931072988744953786966973013243 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) = (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517 : Int) * 1000000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P05AtanSeries.lo) = N3.frac (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt17 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt18 : ((244978663126864154174 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (-1976427207398611789541300709539453943122019954269220025955502242742192867097884559951193507639058655723271204033295453063889695721095902619302206940979973 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) = (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539 : Int) * 1000000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P05AtanSeries.hi) = N3.frac (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P05AtanShifted.lo = N3.frac (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be298da8c06451fe
  have hBridge21 : q11EdgeS003G025082P05AtanShifted.hi = N3.frac (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c82934b995f138b0
  have hInt22 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt23 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt24 : (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) = (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P05AtanSeries.lo) = q11EdgeS003G025082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt27 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt28 : (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) = (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P05AtanSeries.hi) = q11EdgeS003G025082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c9f556d12e286e00 : q11EdgeS003G025082P05AtanPositive.lo = N3.frac (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_675fd20fee078795 : q11EdgeS003G025082P05AtanPositive.hi = N3.frac (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P05AtanPositive_exact : atanP q11EdgeS003G025082P05AtanMagnitude = q11EdgeS003G025082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P05AtanMagnitude q11EdgeS003G025082P05AtanReduced q11EdgeS003G025082P05AtanShifted q11EdgeS003G025082P05AtanPositive
    q11EdgeS003G025082P05AtanReduced_exact q11EdgeS003G025082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P05AtanMagnitude = N3.frac (3764715123542088728293) (903150334825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt7 : (1 : Int) * 903150334825000000000 < (3764715123542088728293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2861564788717088728292 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P05AtanShifted.lo = N3.frac (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be298da8c06451fe
  have hBridge24 : q11EdgeS003G025082P05AtanShifted.hi = N3.frac (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c82934b995f138b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt32 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt33 : ((157079632679489661923 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) - (4657043892509047849274705794690327597603220443270865953326043226112933171720726374112197311248311432695897751110243243802626904194919536114480617424442335754464229334539 : Int) * 100000000000000000000) * (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) = (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741 : Int) * 100000000000000000000 * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P05AtanShifted.hi) = N3.frac (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt42 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt43 : ((314159265358979323847 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) - (4657043892491058590808830710250946863423875407167236780844376803378278600404320559626410382504298570957608760020768160323514508339536878631115294283198604541112236630517 : Int) * 200000000000000000000) * (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) = (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443 : Int) * 200000000000000000000 * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P05AtanShifted.lo) = N3.frac (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P05AtanPositive.lo = N3.frac (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9f556d12e286e00
  have hBridge46 : q11EdgeS003G025082P05AtanPositive.hi = N3.frac (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_675fd20fee078795
  have hInt47 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt48 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt49 : (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) = (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P05AtanShifted.hi) = q11EdgeS003G025082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt52 : (((47206878662109375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt53 : (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) = (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P05AtanShifted.lo) = q11EdgeS003G025082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P05AtanValue_exact : atanI q11EdgeS003G025082P05AtanArgument = q11EdgeS003G025082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P05AtanArgument q11EdgeS003G025082P05AtanMagnitude q11EdgeS003G025082P05AtanPositive q11EdgeS003G025082P05AtanValue
    q11EdgeS003G025082P05AtanMagnitude_exact q11EdgeS003G025082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P05AtanArgument = N3.frac (3764715123542088728293) (903150334825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt7 : (0 : Int) * 903150334825000000000 ≤ (3764715123542088728293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3764715123542088728293 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P05AtanPositive.lo = N3.frac (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9f556d12e286e00
  have hBridge10 : q11EdgeS003G025082P05AtanPositive.hi = N3.frac (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443) (((47206878662109375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_675fd20fee078795
  have hInt11 : 0 < ((47206878662109375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt12 : (1468229678292 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) ≤ (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12618518518515667012058518883184334318286583138728292626142524896183490799591112295547959960252060211705774290269021842519681641399883401561763184722608263319020965462016 rfl
  have hInt13 : (26412363111993464558935084281751709738379127403371162932920230713984907061292319927571307834082280932257684443791581498656149837868809343584694900876197988957241803530741 : Int) * 1099511627776 < ((1468229678292 : Int)+1) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7160880296286459765975281164785167394936534693196964585701093600002864537570922673534299508758224917562889145316210520145876732504087174138891370413391736680979034537983 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P05AtanPositive.lo) = N3.frac (1468229678292) 1099511627776 := root129_rdn_cert (1468229678292 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((47206878662109375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt16 : ((1468229678294 : Int)-1) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) < (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12618518670749437810718536155473761426359533924747804546591845117986272874986747791117877181009277288404059703036518714906241679699599205277756735126249914702788472864767 rfl
  have hInt17 : (26412363112011453817499856360265101106448641439714639613968012725879187918667943834538026539512103968841384732226108007781605550902118162881388015886961573049097069010443 : Int) * 1099511627776 ≤ (1468229678294 : Int) * ((47206878662109375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7160880144052688967315263892495740286863583907177452665251773378200082462175287177964382288001007840864603732548713647759316694204371370422897820009750085297211527135232 rfl
  have hBridge18 : (rup q11EdgeS003G025082P05AtanPositive.hi) = N3.frac (1468229678294) 1099511627776 := root129_rup_cert (1468229678294 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P05AtanValue.lo = N3.frac (367057419573) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G025082P05AtanValue.hi = N3.frac (734114839147) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1468229678292 : Int) * 274877906944 = (367057419573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P05AtanPositive.lo) = q11EdgeS003G025082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1468229678294 : Int) * 549755813888 = (734114839147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P05AtanPositive.hi) = q11EdgeS003G025082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P05 : EV := ⟨⟨((-215572406055 : Rat) / 549755813888), ((-431144812107 : Rat) / 1099511627776)⟩, ⟨((907707118091 : Rat) / 2199023255552), ((907707118093 : Rat) / 2199023255552)⟩, ⟨((367057419573 : Rat) / 274877906944), ((734114839147 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G025082P05AtU_exact : edge q11EdgeS003G025082P05U q11EdgeS003G025082Y = q11EdgeS003G025082P05 := by
  refine q11Edge082_exact q11EdgeS003G025082P05U q11EdgeS003G025082Y q11EdgeS003G025082P05LogArgument q11EdgeS003G025082P05AtanArgument q11EdgeS003G025082P05LogValue q11EdgeS003G025082P05AtanValue q11EdgeS003G025082P05
    q11EdgeS003G025082P05LogArgument_exact q11EdgeS003G025082P05AtanArgument_exact q11EdgeS003G025082P05LogValue_exact q11EdgeS003G025082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P05U = N3.frac (3764715123542088728293) (2562217007859843222500) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (2562217007859843222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562217007859843222499 rfl
  have hInt18 : (0 : Int) * 2562217007859843222500 ≤ (3764715123542088728293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3764715123542088728293 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P05LogValue.lo = N3.frac (907707118091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P05LogValue.hi = N3.frac (907707118093) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (907707118091 : Int) * (2199023255552 : Int) = (907707118091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) = N3.frac (907707118091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (907707118093 : Int) * (2199023255552 : Int) = (907707118093 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) = N3.frac (907707118093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P05AtanValue.lo = N3.frac (367057419573) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G025082P05AtanValue.hi = N3.frac (734114839147) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((907707118091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1291316137461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1291316137461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3764715123542088728293 : Int) * (-1291316137461 : Int) * (5634374786054656815270272696320000 : Int) = (-4861437391973381445483462267884073 : Int) * 2562217007859843222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4861437391973381445483462267884073) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (367057419573 : Int) * (2200927650802600318464950272 : Int) = (1035962598085485807905390625 : Int) * 1024886803143937289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.lo) = N3.frac (1035962598085485807905390625) (2200927650802600318464950272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4861437391973381445483462267884073 : Int) * 2200927650802600318464950272 + (1035962598085485807905390625 : Int) * 5634374786054656815270272696320000) * (5634374786054656815270272696320000 : Int) = (-2209373140874537777245662267884073 : Int) * 5634374786054656815270272696320000 * 2200927650802600318464950272 := rfl
  have hBridge57 : ((q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.lo)) = N3.frac (-2209373140874537777245662267884073) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((907707118093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1291316137459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1291316137459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3764715123542088728293 : Int) * (-1291316137459 : Int) * (5634374786054656815270272696320000 : Int) = (-4861437391965852015236378090427487 : Int) * 2562217007859843222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4861437391965852015236378090427487) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (734114839147 : Int) * (4401855301605200636929900544 : Int) = (2071925196173793960607109375 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.hi) = N3.frac (2071925196173793960607109375) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4861437391965852015236378090427487 : Int) * 4401855301605200636929900544 + (2071925196173793960607109375 : Int) * 5634374786054656815270272696320000) * (5634374786054656815270272696320000 : Int) = (-2209373140863395745659278090427487 : Int) * 5634374786054656815270272696320000 * 4401855301605200636929900544 := rfl
  have hBridge77 : ((q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.hi)) = N3.frac (-2209373140863395745659278090427487) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5634374786054656815270272696320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-431144812110 : Int) * 5634374786054656815270272696320000 ≤ (-2209373140874537777245662267884073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3319669159249686526988616940388352 rfl
  have hInt80 : (-2209373140874537777245662267884073 : Int) * 1099511627776 < ((-431144812110 : Int)+1) * 5634374786054656815270272696320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2314705626804970288281655755931647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.lo))) = N3.frac (-431144812110) 1099511627776 := root129_rdn_cert (-431144812110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5634374786054656815270272696320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-431144812107 : Int)-1) * 5634374786054656815270272696320000 < (-2209373140863395745659278090427487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4301712873417247409829787979481087 rfl
  have hInt84 : (-2209373140863395745659278090427487 : Int) * 1099511627776 ≤ (-431144812107 : Int) * 5634374786054656815270272696320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1332661912637409405440484716838912 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.hi))) = N3.frac (-431144812107) 1099511627776 := root129_rup_cert (-431144812107 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P05.g.lo = N3.frac (-215572406055) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-431144812110 : Int) * 549755813888 = (-215572406055 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.lo))) = q11EdgeS003G025082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P05.g.hi = N3.frac (-431144812107) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-431144812107 : Int) * 1099511627776 = (-431144812107 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P05AtanValue.hi))) = q11EdgeS003G025082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P05.l.lo = N3.frac (907707118091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (907707118091 : Int) * 2199023255552 = (907707118091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.lo) = q11EdgeS003G025082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P05.l.hi = N3.frac (907707118093) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (907707118093 : Int) * 2199023255552 = (907707118093 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P05LogValue.hi) = q11EdgeS003G025082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P05.a.lo = N3.frac (367057419573) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (367057419573 : Int) * 274877906944 = (367057419573 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G025082P05AtanValue.lo = q11EdgeS003G025082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P05.a.hi = N3.frac (734114839147) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (734114839147 : Int) * 549755813888 = (734114839147 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G025082P05AtanValue.hi = q11EdgeS003G025082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P05_exact : edge (q11EdgeS003G025082X - pinnedEdge 5) q11EdgeS003G025082Y = q11EdgeS003G025082P05 := by
  rw [q11EdgeS003G025082P05U_exact]
  exact q11EdgeS003G025082P05AtU_exact

end Li2Lean.P0.Q11Data
end
