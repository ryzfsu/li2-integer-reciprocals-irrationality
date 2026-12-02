/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082P08U : Rat := ((232632673132145248319 : Rat) / 404445669809923405000)
def q11EdgeS004G032082P08LogArgument : Rat := ((204796800311801073749014070027290172325761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082P08AtanArgument : Rat := ((33233239018877892617 : Rat) / 55453389087500000000)
theorem q11EdgeS004G032082P08U_exact : q11EdgeS004G032082X - pinnedEdge 8 = q11EdgeS004G032082P08U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (40 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (232632673132145248319 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 8) = N3.frac (232632673132145248319) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P08U = N3.frac (232632673132145248319) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (232632673132145248319 : Int) * 404445669809923405000 = (232632673132145248319 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 8) = q11EdgeS004G032082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P08LogArgument_exact : q11EdgeS004G032082P08U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P08LogArgument := by
  have hBridge1 : q11EdgeS004G032082P08U = N3.frac (232632673132145248319) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232632673132145248319 : Int) * (232632673132145248319 : Int) * (163576299827997588403941811966794025000000 : Int) = (54117960608607533698857820027290172325761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082P08U * q11EdgeS004G032082P08U) = N3.frac (54117960608607533698857820027290172325761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08U ^ 2) = (q11EdgeS004G032082P08U * q11EdgeS004G032082P08U) := pow_two q11EdgeS004G032082P08U
  have hBridge8 : (q11EdgeS004G032082P08U ^ 2) = N3.frac (54117960608607533698857820027290172325761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54117960608607533698857820027290172325761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (204796800311801073749014070027290172325761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P08U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P08LogArgument = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204796800311801073749014070027290172325761 : Int) * 163576299827997588403941811966794025000000 = (204796800311801073749014070027290172325761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P08U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P08AtanArgument_exact : q11EdgeS004G032082P08U / q11EdgeS004G032082Y = q11EdgeS004G032082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P08U = N3.frac (232632673132145248319) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232632673132145248319 : Int) * 80889133961984681 * (55453389087500000000 : Int) = (33233239018877892617 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P08U / q11EdgeS004G032082Y) = N3.frac (33233239018877892617) (55453389087500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P08AtanArgument = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hInt10 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33233239018877892617 : Int) * 55453389087500000000 = (33233239018877892617 : Int) * 55453389087500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P08U / q11EdgeS004G032082Y) = q11EdgeS004G032082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P08LogK : Int := 0
def q11EdgeS004G032082P08LogDown : Rat := ((688291835403 : Rat) / 549755813888)
def q11EdgeS004G032082P08LogUp : Rat := ((1376583670807 : Rat) / 1099511627776)
def q11EdgeS004G032082P08LogY : Rat := ((138536021515 : Rat) / 1238047649291)
theorem q11EdgeS004G032082P08LogK_exact : logRed q11EdgeS004G032082P08LogArgument = q11EdgeS004G032082P08LogK := by
  have hBridge1 : q11EdgeS004G032082P08LogArgument = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15604266425247902975698012878719513435841 : Int) * 204796800311801073749014070027290172325761 + (-19536472205716580556315495640693094646281 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P08LogArgument.num = (204796800311801073749014070027290172325761 : Int) ∧ q11EdgeS004G032082P08LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (15604266425247902975698012878719513435841) (-19536472205716580556315495640693094646281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 204796800311801073749014070027290172325761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (204796800311801073749014070027290172325761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 204796800311801073749014070027290172325761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (327152599655995176807883623933588050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204796800311801073749014070027290172325761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (204796800311801073749014070027290172325761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P08LogArgument / pow2z (1 : Int)) = N3.frac (204796800311801073749014070027290172325761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (327152599655995176807883623933588050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327152599655995176807883623933588049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (204796800311801073749014070027290172325761 : Int) * 3 ≤ (4 : Int) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694219997688577485984492285652481683022717 rfl
  have hBridge42 : (q11EdgeS004G032082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (327152599655995176807883623933588050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327152599655995176807883623933588049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (204796800311801073749014070027290172325761 : Int) * 3 < (2 : Int) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39914798376587132368725037785305583022716 rfl
  have hBridge46 : (q11EdgeS004G032082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 204796800311801073749014070027290172325761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G032082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G032082P08LogDown_exact : rdn (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK) = q11EdgeS004G032082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogArgument = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204796800311801073749014070027290172325761 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (204796800311801073749014070027290172325761 : Int) * 163576299827997588403941811966794025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK) = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163576299827997588403941811966794025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1376583670806 : Int) * 163576299827997588403941811966794025000000 ≤ (204796800311801073749014070027290172325761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57036282469364773556332602377290697937536 rfl
  have hInt18 : (204796800311801073749014070027290172325761 : Int) * 1099511627776 < ((1376583670806 : Int)+1) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106540017358632814847609209589503327062463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK)) = N3.frac (1376583670806) 1099511627776 := root129_rdn_cert (1376583670806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P08LogDown = N3.frac (688291835403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1376583670806 : Int) * 549755813888 = (688291835403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK)) = q11EdgeS004G032082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P08LogUp_exact : rup (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK) = q11EdgeS004G032082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogArgument = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204796800311801073749014070027290172325761 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (204796800311801073749014070027290172325761 : Int) * 163576299827997588403941811966794025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK) = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163576299827997588403941811966794025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1376583670807 : Int)-1) * 163576299827997588403941811966794025000000 < (204796800311801073749014070027290172325761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57036282469364773556332602377290697937535 rfl
  have hInt18 : (204796800311801073749014070027290172325761 : Int) * 1099511627776 ≤ (1376583670807 : Int) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106540017358632814847609209589503327062464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK)) = N3.frac (1376583670807) 1099511627776 := root129_rup_cert (1376583670807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P08LogUp = N3.frac (1376583670807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1376583670807 : Int) * 1099511627776 = (1376583670807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P08LogArgument / pow2z q11EdgeS004G032082P08LogK)) = q11EdgeS004G032082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P08LogY_exact : logCoordinate q11EdgeS004G032082P08LogDown = q11EdgeS004G032082P08LogY := by
  have hBridge1 : q11EdgeS004G032082P08LogDown = N3.frac (688291835403) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((688291835403 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (138536021515 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P08LogDown - (1 : Rat)) = N3.frac (138536021515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((688291835403 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1238047649291 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P08LogDown + (1 : Rat)) = N3.frac (1238047649291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138536021515 : Int) * 549755813888 * (1238047649291 : Int) = (138536021515 : Int) * 549755813888 * (1238047649291 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P08LogDown - (1 : Rat)) / (q11EdgeS004G032082P08LogDown + (1 : Rat))) = N3.frac (138536021515) (1238047649291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P08LogDown = ((q11EdgeS004G032082P08LogDown - (1 : Rat)) / (q11EdgeS004G032082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P08LogDown = N3.frac (138536021515) (1238047649291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt23 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138536021515 : Int) * 1238047649291 = (138536021515 : Int) * 1238047649291 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P08LogDown = q11EdgeS004G032082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P08LogH0 : Rat := ((5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868 : Rat) / 5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893)
def q11EdgeS004G032082P08LogH1 : Rat := ((1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911 : Rat) / 3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853)
def q11EdgeS004G032082P08LogH2 : Rat := ((2518037828329048058134281131457880389884192783278261507769295068059836001888 : Rat) / 12477494821458674365273964332049348319774221354133696262541071412996907790065)
def q11EdgeS004G032082P08LogH3 : Rat := ((234874893742240535654307440391840162055526470991039 : Rat) / 1628105990190309408847956586232639621657304785918373)
def q11EdgeS004G032082P08LogH4 : Rat := ((17033111864379521146886516 : Rat) / 151743436209582122347465419)
def q11EdgeS004G032082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P08LogP1 : Rat := ((19192229257204542895225 : Rat) / 1532761981914970932802681)
def q11EdgeS004G032082P08LogP2 : Rat := ((368341663861098040325139298991637025327800625 : Rat) / 2349359293203909680877282231215930189981680787761)
def q11EdgeS004G032082P08LogP3 : Rat := ((7069297657802367064031646992123444508387841530810740619519064515625 : Rat) / 3601008606481579903397969504198946124032964315767300508669861879652787241)
def q11EdgeS004G032082P08LogP4 : Rat := ((135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625 : Rat) / 5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121)
def q11EdgeS004G032082P08LogP5 : Rat := ((2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625 : Rat) / 8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401)
def q11EdgeS004G032082P08LogP6 : Rat := ((49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625 : Rat) / 12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081)
theorem q11EdgeS004G032082P08LogH6_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 6 0 = q11EdgeS004G032082P08LogH6 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P08LogH5_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 5 1 = q11EdgeS004G032082P08LogH5 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19192229257204542895225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1532761981914970932802681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH6)) = q11EdgeS004G032082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 5 0 q11EdgeS004G032082P08LogH6 q11EdgeS004G032082P08LogH5 q11EdgeS004G032082P08LogH6_exact hBridge32
theorem q11EdgeS004G032082P08LogH4_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 4 2 = q11EdgeS004G032082P08LogH4 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH4 = N3.frac (17033111864379521146886516) (151743436209582122347465419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16860381801064680260829491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19192229257204542895225 : Int) * (1 : Int) * (16860381801064680260829491 : Int) = (19192229257204542895225 : Int) * 1532761981914970932802681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH5) = N3.frac (19192229257204542895225) (16860381801064680260829491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16860381801064680260829491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151743436209582122347465419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16860381801064680260829491 + (19192229257204542895225 : Int) * 9) * (151743436209582122347465419 : Int) = (17033111864379521146886516 : Int) * 9 * 16860381801064680260829491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH5)) = N3.frac (17033111864379521146886516) (151743436209582122347465419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151743436209582122347465419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151743436209582122347465419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17033111864379521146886516 : Int) * 151743436209582122347465419 = (17033111864379521146886516 : Int) * 151743436209582122347465419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH5)) = q11EdgeS004G032082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 4 1 q11EdgeS004G032082P08LogH5 q11EdgeS004G032082P08LogH4 q11EdgeS004G032082P08LogH5_exact hBridge32
theorem q11EdgeS004G032082P08LogH3_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 3 3 = q11EdgeS004G032082P08LogH3 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH3 = N3.frac (234874893742240535654307440391840162055526470991039) (1628105990190309408847956586232639621657304785918373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P08LogH4 = N3.frac (17033111864379521146886516) (151743436209582122347465419) := rfl
  have hInt19 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151743436209582122347465419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232586570027187058406850940890377088808186397988339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19192229257204542895225 : Int) * (17033111864379521146886516 : Int) * (232586570027187058406850940890377088808186397988339 : Int) = (326903387864782463922357071637581892477153286100 : Int) * 1532761981914970932802681 * 151743436209582122347465419 := rfl
  have hBridge23 : ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH4) = N3.frac (326903387864782463922357071637581892477153286100) (232586570027187058406850940890377088808186397988339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232586570027187058406850940890377088808186397988339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1628105990190309408847956586232639621657304785918373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232586570027187058406850940890377088808186397988339 + (326903387864782463922357071637581892477153286100 : Int) * 7) * (1628105990190309408847956586232639621657304785918373 : Int) = (234874893742240535654307440391840162055526470991039 : Int) * 7 * 232586570027187058406850940890377088808186397988339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH4)) = N3.frac (234874893742240535654307440391840162055526470991039) (1628105990190309408847956586232639621657304785918373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1628105990190309408847956586232639621657304785918373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1628105990190309408847956586232639621657304785918373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234874893742240535654307440391840162055526470991039 : Int) * 1628105990190309408847956586232639621657304785918373 = (234874893742240535654307440391840162055526470991039 : Int) * 1628105990190309408847956586232639621657304785918373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH4)) = q11EdgeS004G032082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 3 2 q11EdgeS004G032082P08LogH4 q11EdgeS004G032082P08LogH3 q11EdgeS004G032082P08LogH4_exact hBridge32
theorem q11EdgeS004G032082P08LogH2_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 2 4 = q11EdgeS004G032082P08LogH2 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH2 = N3.frac (2518037828329048058134281131457880389884192783278261507769295068059836001888) (12477494821458674365273964332049348319774221354133696262541071412996907790065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P08LogH3 = N3.frac (234874893742240535654307440391840162055526470991039) (1628105990190309408847956586232639621657304785918373) := rfl
  have hInt19 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1628105990190309408847956586232639621657304785918373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2495498964291734873054792866409869663954844270826739252508214282599381558013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19192229257204542895225 : Int) * (234874893742240535654307440391840162055526470991039 : Int) * (2495498964291734873054792866409869663954844270826739252508214282599381558013 : Int) = (4507772807462637015897653009602145185869702490304451052216157092090888775 : Int) * 1532761981914970932802681 * 1628105990190309408847956586232639621657304785918373 := rfl
  have hBridge23 : ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH3) = N3.frac (4507772807462637015897653009602145185869702490304451052216157092090888775) (2495498964291734873054792866409869663954844270826739252508214282599381558013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2495498964291734873054792866409869663954844270826739252508214282599381558013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12477494821458674365273964332049348319774221354133696262541071412996907790065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2495498964291734873054792866409869663954844270826739252508214282599381558013 + (4507772807462637015897653009602145185869702490304451052216157092090888775 : Int) * 5) * (12477494821458674365273964332049348319774221354133696262541071412996907790065 : Int) = (2518037828329048058134281131457880389884192783278261507769295068059836001888 : Int) * 5 * 2495498964291734873054792866409869663954844270826739252508214282599381558013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH3)) = N3.frac (2518037828329048058134281131457880389884192783278261507769295068059836001888) (12477494821458674365273964332049348319774221354133696262541071412996907790065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12477494821458674365273964332049348319774221354133696262541071412996907790065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12477494821458674365273964332049348319774221354133696262541071412996907790065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2518037828329048058134281131457880389884192783278261507769295068059836001888 : Int) * 12477494821458674365273964332049348319774221354133696262541071412996907790065 = (2518037828329048058134281131457880389884192783278261507769295068059836001888 : Int) * 12477494821458674365273964332049348319774221354133696262541071412996907790065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH3)) = q11EdgeS004G032082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 2 3 q11EdgeS004G032082P08LogH3 q11EdgeS004G032082P08LogH2 q11EdgeS004G032082P08LogH3_exact hBridge32
theorem q11EdgeS004G032082P08LogH1_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 1 5 = q11EdgeS004G032082P08LogH1 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH1 = N3.frac (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911) (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P08LogH2 = N3.frac (2518037828329048058134281131457880389884192783278261507769295068059836001888) (12477494821458674365273964332049348319774221354133696262541071412996907790065) := rfl
  have hInt19 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12477494821458674365273964332049348319774221354133696262541071412996907790065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19192229257204542895225 : Int) * (2518037828329048058134281131457880389884192783278261507769295068059836001888 : Int) * (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) = (9665351855920909262395256435921589011278891051429995095172116837417519237327010623316172017236960 : Int) * 1532761981914970932802681 * 12477494821458674365273964332049348319774221354133696262541071412996907790065 := rfl
  have hBridge23 : ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH2) = N3.frac (9665351855920909262395256435921589011278891051429995095172116837417519237327010623316172017236960) (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 + (9665351855920909262395256435921589011278891051429995095172116837417519237327010623316172017236960 : Int) * 3) * (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) = (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911 : Int) * 3 * 3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH2)) = N3.frac (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911) (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911 : Int) * 3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 = (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911 : Int) * 3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH2)) = q11EdgeS004G032082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 1 4 q11EdgeS004G032082P08LogH2 q11EdgeS004G032082P08LogH1 q11EdgeS004G032082P08LogH2_exact hBridge32
theorem q11EdgeS004G032082P08LogH0_exact : hsum (q11EdgeS004G032082P08LogY ^ 2) 0 6 = q11EdgeS004G032082P08LogH0 := by
  have hBridge1 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt2 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge6 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge8 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P08LogH0 = N3.frac (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868) (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P08LogH1 = N3.frac (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911) (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853) := rfl
  have hInt19 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19192229257204542895225 : Int) * (1284667331314106516301188861874441502264517401827738203285535490540558837898355603650956460845047911 : Int) * (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) = (24655629941821476914317985949477471888213423517647025202390508045277723110442397313572973713300872675902597576819778124975 : Int) * 1532761981914970932802681 * 3825005938374556821116380816315559739759715532328924624571090121109423955983085779082920866483432853 := rfl
  have hBridge23 : ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH1) = N3.frac (24655629941821476914317985949477471888213423517647025202390508045277723110442397313572973713300872675902597576819778124975) (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 + (24655629941821476914317985949477471888213423517647025202390508045277723110442397313572973713300872675902597576819778124975 : Int) * 1) * (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) = (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868 : Int) * 1 * 5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH1)) = N3.frac (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868) (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868 : Int) * 5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 = (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868 : Int) * 5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P08LogY ^ 2) * q11EdgeS004G032082P08LogH1)) = q11EdgeS004G032082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 0 5 q11EdgeS004G032082P08LogH1 q11EdgeS004G032082P08LogH0 q11EdgeS004G032082P08LogH1_exact hBridge32
theorem q11EdgeS004G032082P08LogP0_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P08LogP0 := by
  have hBridge1 : q11EdgeS004G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P08LogP1_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P08LogP1 := by
  have hBridge1 : q11EdgeS004G032082P08LogP1 = N3.frac (19192229257204542895225) (1532761981914970932802681) := rfl
  have hBridge2 : q11EdgeS004G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt4 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge8 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge10 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19192229257204542895225 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1 * 1532761981914970932802681 := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogP0 * (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19192229257204542895225 : Int) * 1532761981914970932802681 = (19192229257204542895225 : Int) * 1532761981914970932802681 := rfl
  have hBridge19 : (q11EdgeS004G032082P08LogP0 * (q11EdgeS004G032082P08LogY ^ 2)) = q11EdgeS004G032082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 0 q11EdgeS004G032082P08LogP0 q11EdgeS004G032082P08LogP1 q11EdgeS004G032082P08LogP0_exact hBridge19
theorem q11EdgeS004G032082P08LogP2_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P08LogP2 := by
  have hBridge1 : q11EdgeS004G032082P08LogP2 = N3.frac (368341663861098040325139298991637025327800625) (2349359293203909680877282231215930189981680787761) := rfl
  have hBridge2 : q11EdgeS004G032082P08LogP1 = N3.frac (19192229257204542895225) (1532761981914970932802681) := rfl
  have hBridge3 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt4 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge8 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge10 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge9.trans hBridge8
  have hInt11 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2349359293203909680877282231215930189981680787761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19192229257204542895225 : Int) * (19192229257204542895225 : Int) * (2349359293203909680877282231215930189981680787761 : Int) = (368341663861098040325139298991637025327800625 : Int) * 1532761981914970932802681 * 1532761981914970932802681 := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogP1 * (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (368341663861098040325139298991637025327800625) (2349359293203909680877282231215930189981680787761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2349359293203909680877282231215930189981680787761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2349359293203909680877282231215930189981680787761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368341663861098040325139298991637025327800625 : Int) * 2349359293203909680877282231215930189981680787761 = (368341663861098040325139298991637025327800625 : Int) * 2349359293203909680877282231215930189981680787761 := rfl
  have hBridge19 : (q11EdgeS004G032082P08LogP1 * (q11EdgeS004G032082P08LogY ^ 2)) = q11EdgeS004G032082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 1 q11EdgeS004G032082P08LogP1 q11EdgeS004G032082P08LogP2 q11EdgeS004G032082P08LogP1_exact hBridge19
theorem q11EdgeS004G032082P08LogP3_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P08LogP3 := by
  have hBridge1 : q11EdgeS004G032082P08LogP3 = N3.frac (7069297657802367064031646992123444508387841530810740619519064515625) (3601008606481579903397969504198946124032964315767300508669861879652787241) := rfl
  have hBridge2 : q11EdgeS004G032082P08LogP2 = N3.frac (368341663861098040325139298991637025327800625) (2349359293203909680877282231215930189981680787761) := rfl
  have hBridge3 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt4 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge8 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge10 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge9.trans hBridge8
  have hInt11 : (2349359293203909680877282231215930189981680787761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3601008606481579903397969504198946124032964315767300508669861879652787241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (368341663861098040325139298991637025327800625 : Int) * (19192229257204542895225 : Int) * (3601008606481579903397969504198946124032964315767300508669861879652787241 : Int) = (7069297657802367064031646992123444508387841530810740619519064515625 : Int) * 2349359293203909680877282231215930189981680787761 * 1532761981914970932802681 := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogP2 * (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (7069297657802367064031646992123444508387841530810740619519064515625) (3601008606481579903397969504198946124032964315767300508669861879652787241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3601008606481579903397969504198946124032964315767300508669861879652787241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3601008606481579903397969504198946124032964315767300508669861879652787241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7069297657802367064031646992123444508387841530810740619519064515625 : Int) * 3601008606481579903397969504198946124032964315767300508669861879652787241 = (7069297657802367064031646992123444508387841530810740619519064515625 : Int) * 3601008606481579903397969504198946124032964315767300508669861879652787241 := rfl
  have hBridge19 : (q11EdgeS004G032082P08LogP2 * (q11EdgeS004G032082P08LogY ^ 2)) = q11EdgeS004G032082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 2 q11EdgeS004G032082P08LogP2 q11EdgeS004G032082P08LogP3 q11EdgeS004G032082P08LogP2_exact hBridge19
theorem q11EdgeS004G032082P08LogP4_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P08LogP4 := by
  have hBridge1 : q11EdgeS004G032082P08LogP4 = N3.frac (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625) (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121) := rfl
  have hBridge2 : q11EdgeS004G032082P08LogP3 = N3.frac (7069297657802367064031646992123444508387841530810740619519064515625) (3601008606481579903397969504198946124032964315767300508669861879652787241) := rfl
  have hBridge3 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt4 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge8 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge10 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge9.trans hBridge8
  have hInt11 : (3601008606481579903397969504198946124032964315767300508669861879652787241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7069297657802367064031646992123444508387841530810740619519064515625 : Int) * (19192229257204542895225 : Int) * (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 : Int) = (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625 : Int) * 3601008606481579903397969504198946124032964315767300508669861879652787241 * 1532761981914970932802681 := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogP3 * (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625) (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625 : Int) * 5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 = (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625 : Int) * 5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 := rfl
  have hBridge19 : (q11EdgeS004G032082P08LogP3 * (q11EdgeS004G032082P08LogY ^ 2)) = q11EdgeS004G032082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 3 q11EdgeS004G032082P08LogP3 q11EdgeS004G032082P08LogP4 q11EdgeS004G032082P08LogP3_exact hBridge19
theorem q11EdgeS004G032082P08LogP5_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P08LogP5 := by
  have hBridge1 : q11EdgeS004G032082P08LogP5 = N3.frac (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625) (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401) := rfl
  have hBridge2 : q11EdgeS004G032082P08LogP4 = N3.frac (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625) (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121) := rfl
  have hBridge3 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt4 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge8 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge10 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge9.trans hBridge8
  have hInt11 : (5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135675581335962138100295575246262836286291206241050838951672620193891598243734499750390625 : Int) * (19192229257204542895225 : Int) * (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 : Int) = (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625 : Int) * 5519489088563574056444993962937315641788911302061940295196378241139139907623500402717057527393121 * 1532761981914970932802681 := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogP4 * (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625) (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625 : Int) * 8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 = (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625 : Int) * 8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 := rfl
  have hBridge19 : (q11EdgeS004G032082P08LogP4 * (q11EdgeS004G032082P08LogY ^ 2)) = q11EdgeS004G032082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 4 q11EdgeS004G032082P08LogP4 q11EdgeS004G032082P08LogP5 q11EdgeS004G032082P08LogP4_exact hBridge19
theorem q11EdgeS004G032082P08LogP6_exact : (q11EdgeS004G032082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P08LogP6 := by
  have hBridge1 : q11EdgeS004G032082P08LogP6 = N3.frac (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625) (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081) := rfl
  have hBridge2 : q11EdgeS004G032082P08LogP5 = N3.frac (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625) (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401) := rfl
  have hBridge3 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hInt4 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge8 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge10 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge9.trans hBridge8
  have hInt11 : (8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2603916861604287169310559808726986324874686759336635096054688598216645666090711471414282130098677563262197265625 : Int) * (19192229257204542895225 : Int) * (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 : Int) = (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625 : Int) * 8460063034544760295154067680938635422135111420692014769548637643388289401853277145355368906945582294622530904904209757401 * 1532761981914970932802681 := rfl
  have hBridge15 : (q11EdgeS004G032082P08LogP5 * (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625) (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625 : Int) * 12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 = (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625 : Int) * 12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 := rfl
  have hBridge19 : (q11EdgeS004G032082P08LogP5 * (q11EdgeS004G032082P08LogY ^ 2)) = q11EdgeS004G032082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08LogY ^ 2) 5 q11EdgeS004G032082P08LogP5 q11EdgeS004G032082P08LogP6 q11EdgeS004G032082P08LogP5_exact hBridge19
def q11EdgeS004G032082P08LogPositive : QI := ⟨((61775709641 : Rat) / 274877906944), ((247102838567 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P08LogPositive_exact : logPos q11EdgeS004G032082P08LogArgument q11EdgeS004G032082P08LogK = q11EdgeS004G032082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P08LogArgument q11EdgeS004G032082P08LogK q11EdgeS004G032082P08LogDown q11EdgeS004G032082P08LogUp q11EdgeS004G032082P08LogY q11EdgeS004G032082P08LogH0 q11EdgeS004G032082P08LogP6 q11EdgeS004G032082P08LogPositive
    q11EdgeS004G032082P08LogDown_exact q11EdgeS004G032082P08LogUp_exact q11EdgeS004G032082P08LogY_exact q11EdgeS004G032082P08LogH0_exact q11EdgeS004G032082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P08LogDown = N3.frac (688291835403) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P08LogUp = N3.frac (1376583670807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P08LogY = N3.frac (138536021515) (1238047649291) := rfl
  have hBridge7 : q11EdgeS004G032082P08LogH0 = N3.frac (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868) (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893) := rfl
  have hBridge8 : q11EdgeS004G032082P08LogP6 = N3.frac (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625) (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (688291835403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688291835402 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1238047649291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238047649290 rfl
  have hInt15 : (0 : Int) * 1238047649291 ≤ (138536021515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138536021515 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G032082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138536021515 : Int) * (5887479312881340361456086888839951819427845638057213260499596394913362278594763459044843626226589402849316514675437140003868 : Int) * (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) = (815627960758446784956718329960040978647819418303992999057515385814533993188393574528572277952737407778203914980121172869605924431220020 : Int) * 1238047649291 * 5862823682939518884541768902890474347539632214539566235297205886868084555484321061731270652513288530173413917098617361878893 := rfl
  have hBridge21 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0) = N3.frac (815627960758446784956718329960040978647819418303992999057515385814533993188393574528572277952737407778203914980121172869605924431220020) (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (815627960758446784956718329960040978647819418303992999057515385814533993188393574528572277952737407778203914980121172869605924431220020 : Int) * (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) = (1631255921516893569913436659920081957295638836607985998115030771629067986376787149057144555905474815556407829960242345739211848862440040 : Int) * 1 * 7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) = N3.frac (1631255921516893569913436659920081957295638836607985998115030771629067986376787149057144555905474815556407829960242345739211848862440040) (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16054089455022955538960573321003921349264420760054509625231787568157430163825218026624948636675875333636330494442195741976418730259382110209431059011873664571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138536021515 : Int) * (49974969374610032861269575015981492540141410085729936867503487929674196957963434993952847396775316918955574347166923315131015869140625 : Int) * (16054089455022955538960573321003921349264420760054509625231787568157430163825218026624948636675875333636330494442195741976418730259382110209431059011873664571 : Int) = (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * 1238047649291 * 12967262983954409989457392858448713897162648718038298094843878519055175326923270952788891237104807089406969692024161795082402073113102860012392081 := rfl
  have hBridge31 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) = N3.frac (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875) (16054089455022955538960573321003921349264420760054509625231787568157430163825218026624948636675875333636330494442195741976418730259382110209431059011873664571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1238047649291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (138536021515 : Int) * (138536021515 : Int) * (1532761981914970932802681 : Int) = (19192229257204542895225 : Int) * 1238047649291 * 1238047649291 := rfl
  have hBridge36 : (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) = N3.frac (19192229257204542895225) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G032082P08LogY ^ 2) = (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogY) := pow_two q11EdgeS004G032082P08LogY
  have hBridge38 : (q11EdgeS004G032082P08LogY ^ 2) = N3.frac (19192229257204542895225) (1532761981914970932802681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1532761981914970932802681 - (19192229257204542895225 : Int) * 1) * (1532761981914970932802681 : Int) = (1513569752657766389907456 : Int) * 1 * 1532761981914970932802681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2)) = N3.frac (1513569752657766389907456) (1532761981914970932802681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16054089455022955538960573321003921349264420760054509625231787568157430163825218026624948636675875333636330494442195741976418730259382110209431059011873664571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1532761981914970932802681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15853070791347904305663268028336630235021520485129818475948903941523931826546804394809131724592662238110071394140257842673708907222053944366276336776271364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1513569752657766389907456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * 1532761981914970932802681 * (15853070791347904305663268028336630235021520485129818475948903941523931826546804394809131724592662238110071394140257842673708907222053944366276336776271364096 : Int) = (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * 16054089455022955538960573321003921349264420760054509625231787568157430163825218026624948636675875333636330494442195741976418730259382110209431059011873664571 * (1513569752657766389907456 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))) = N3.frac (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875) (15853070791347904305663268028336630235021520485129818475948903941523931826546804394809131724592662238110071394140257842673708907222053944366276336776271364096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15853070791347904305663268028336630235021520485129818475948903941523931826546804394809131724592662238110071394140257842673708907222053944366276336776271364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * (7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 : Int) = (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * 1 * 15853070791347904305663268028336630235021520485129818475948903941523931826546804394809131724592662238110071394140257842673708907222053944366276336776271364096 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2)))) = N3.frac (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875) (7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G032082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G032082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G032082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G032082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1376583670807 : Int) * 549755813888 - (688291835403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G032082P08LogUp - q11EdgeS004G032082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1376583670806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (688291835403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1376583670806 : Int) = (1 : Int) * 1099511627776 * (688291835403 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G032082P08LogUp - q11EdgeS004G032082P08LogDown) / q11EdgeS004G032082P08LogDown) = N3.frac (1) (1376583670806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1631255921516893569913436659920081957295638836607985998115030771629067986376787149057144555905474815556407829960242345739211848862440040 : Int) * 7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 - (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * 7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863) * (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) = (411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915 : Int) * 7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 * 7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) = N3.frac (411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915) (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G032082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915 : Int) * 1 + (0 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) * (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) = (411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogK : Rat) * L2.lo)) = N3.frac (411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915) (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1631255921516893569913436659920081957295638836607985998115030771629067986376787149057144555905474815556407829960242345739211848862440040 : Int) * 7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 + (6923333432492441607203698854628918519382842388779120528356054908162887356708769980905555561855177046305372959088298967681345539491072049560546875 : Int) * 7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863) * (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) = (411503270276906187178839495064307593381895210162170827263459108032483283236329321060932611600998540059407030245449897061920627032260631667131312703636811151165 : Int) * 7258455078870874455933439427926515821207378632669406569520500338977478970129186352483520930090572565921227624648287575900443353679314863 * 7926535395673952152831634014168315117510760242564909237974451970761965913273402197404565862296331119055035697070128921336854453611026972183138168388135682048 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) = N3.frac (411503270276906187178839495064307593381895210162170827263459108032483283236329321060932611600998540059407030245449897061920627032260631667131312703636811151165) (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1376583670806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((411503270276906187178839495064307593381895210162170827263459108032483283236329321060932611600998540059407030245449897061920627032260631667131312703636811151165 : Int) * 1376583670806 + (1 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) * (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) = (411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 * 1376583670806 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogUp - q11EdgeS004G032082P08LogDown) / q11EdgeS004G032082P08LogDown)) = N3.frac (411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613) (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G032082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613 : Int) * 1 + (0 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) * (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Int) = (411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogUp - q11EdgeS004G032082P08LogDown) / q11EdgeS004G032082P08LogDown)) + ((q11EdgeS004G032082P08LogK : Rat) * L2.hi)) = N3.frac (411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613) (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (247102838564 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 ≤ (411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260405266474926575462405857775256537602235178408650996533090210617248899547803996776277883903560959548708429893393389466900897824134910279420062289257885073408 rfl
  have hInt114 : (411503270273707607133027987041779484511056649806215954079843154348382785868758067102133159869820173389829938450056814754821832909191850027886437416739838494915 : Int) * 1099511627776 < ((247102838564 : Int)+1) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570624409925756371841701599497624254542750437623843037439008194628765226418351910824176830286891528953004816129806391361912480960012320294884854608401457479679 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogK : Rat) * L2.lo))) = N3.frac (247102838564) 1099511627776 := root129_rdn_cert (247102838564 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((247102838567 : Int)-1) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 < (411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1577710825642261142852983117049769542618019744541728254363745334079132406782038042988034878776740587178093341981837890937752048858350431962336710750515369082879 rfl
  have hInt118 : (411503270278236313138657543337167579109713507102685484307137158097371522142247835674574536562236140092416972068961213403682169800938840603918650030923071223613 : Int) * 1099511627776 ≤ (247102838567 : Int) * 1831029676400682947304107457272880792144985616032494033972098405246014125966155907600454714190452488501713246023199780828813378784147230574304916897659342553088 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253318850758421804451124340223111249526965871490765779608353071166881719184117864612419835413711901323619904041361889891061329925796798611968206147143973470208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogUp - q11EdgeS004G032082P08LogDown) / q11EdgeS004G032082P08LogDown)) + ((q11EdgeS004G032082P08LogK : Rat) * L2.hi))) = N3.frac (247102838567) 1099511627776 := root129_rup_cert (247102838567 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G032082P08LogPositive.lo = N3.frac (61775709641) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G032082P08LogPositive.hi = N3.frac (247102838567) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (247102838564 : Int) * 274877906944 = (61775709641 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogK : Rat) * L2.lo))) = q11EdgeS004G032082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (247102838567 : Int) * 1099511627776 = (247102838567 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P08LogY * q11EdgeS004G032082P08LogP6) / ((1 : Rat) - (q11EdgeS004G032082P08LogY ^ 2))))) + ((q11EdgeS004G032082P08LogUp - q11EdgeS004G032082P08LogDown) / q11EdgeS004G032082P08LogDown)) + ((q11EdgeS004G032082P08LogK : Rat) * L2.hi))) = q11EdgeS004G032082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G032082P08LogValue : QI := ⟨((61775709641 : Rat) / 274877906944), ((247102838567 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P08LogValue_exact : logI q11EdgeS004G032082P08LogArgument = q11EdgeS004G032082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P08LogArgument q11EdgeS004G032082P08LogK q11EdgeS004G032082P08LogPositive q11EdgeS004G032082P08LogValue q11EdgeS004G032082P08LogK_exact q11EdgeS004G032082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P08LogArgument = N3.frac (204796800311801073749014070027290172325761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (204796800311801073749014070027290172325761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204796800311801073749014070027290172325760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P08LogPositive.lo = N3.frac (61775709641) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G032082P08LogPositive.hi = N3.frac (247102838567) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082P08LogValue.lo = N3.frac (61775709641) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G032082P08LogValue.hi = N3.frac (247102838567) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61775709641 : Int) * 274877906944 = (61775709641 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G032082P08LogPositive.lo = q11EdgeS004G032082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (247102838567 : Int) * 1099511627776 = (247102838567 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082P08LogPositive.hi = q11EdgeS004G032082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P08AtanMagnitude : Rat := ((33233239018877892617 : Rat) / 55453389087500000000)
def q11EdgeS004G032082P08AtanReduced : Rat := ((33233239018877892617 : Rat) / 55453389087500000000)
def q11EdgeS004G032082P08AtanRatio : Rat := ((11013088950255785234 : Rat) / 144140017193877892617)
def q11EdgeS004G032082P08AtanDown : Rat := ((84008727029 : Rat) / 1099511627776)
def q11EdgeS004G032082P08AtanUp : Rat := ((42004363515 : Rat) / 549755813888)
def q11EdgeS004G032082P08AtanIndex : Nat := 2
theorem q11EdgeS004G032082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P08AtanArgument = q11EdgeS004G032082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P08AtanArgument = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt5 : (0 : Int) * 55453389087500000000 ≤ (33233239018877892617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33233239018877892617 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P08AtanMagnitude = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hInt8 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33233239018877892617 : Int) * 55453389087500000000 = (33233239018877892617 : Int) * 55453389087500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P08AtanArgument = q11EdgeS004G032082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P08AtanMagnitude = q11EdgeS004G032082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P08AtanMagnitude = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (33233239018877892617 : Int) * 1 ≤ (1 : Int) * 55453389087500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22220150068622107383 rfl
  have hBridge6 : q11EdgeS004G032082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P08AtanReduced = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hInt8 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33233239018877892617 : Int) * 55453389087500000000 = (33233239018877892617 : Int) * 55453389087500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P08AtanMagnitude = q11EdgeS004G032082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P08AtanIndex_exact : atIdx q11EdgeS004G032082P08AtanReduced = q11EdgeS004G032082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P08AtanReduced = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt12 : (1 : Int) * 55453389087500000000 ≤ (33233239018877892617 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210412523063523140936 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt24 : (3 : Int) * 55453389087500000000 ≤ (33233239018877892617 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99505744888523140936 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (33233239018877892617 : Int) * 8 < (5 : Int) * 55453389087500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11401033286476859063 rfl
  have hBridge37 : q11EdgeS004G032082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G032082P08AtanIndex]
theorem q11EdgeS004G032082P08AtanRatio_exact : (q11EdgeS004G032082P08AtanReduced - (q11EdgeS004G032082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P08AtanReduced * ((q11EdgeS004G032082P08AtanIndex : Rat) / 4)) = q11EdgeS004G032082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P08AtanReduced = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G032082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((33233239018877892617 : Int) * 2 - (1 : Int) * 55453389087500000000) * (55453389087500000000 : Int) = (5506544475127892617 : Int) * 55453389087500000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G032082P08AtanReduced - ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (5506544475127892617) (55453389087500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110906778175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33233239018877892617 : Int) * (1 : Int) * (110906778175000000000 : Int) = (33233239018877892617 : Int) * 55453389087500000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G032082P08AtanReduced * ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (33233239018877892617) (110906778175000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (110906778175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110906778175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 110906778175000000000 + (33233239018877892617 : Int) * 1) * (110906778175000000000 : Int) = (144140017193877892617 : Int) * 1 * 110906778175000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P08AtanReduced * ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (144140017193877892617) (110906778175000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (110906778175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144140017193877892617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144140017193877892617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5506544475127892617 : Int) * 110906778175000000000 * (144140017193877892617 : Int) = (11013088950255785234 : Int) * 55453389087500000000 * (144140017193877892617 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P08AtanReduced - ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P08AtanReduced * ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11013088950255785234) (144140017193877892617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P08AtanRatio = N3.frac (11013088950255785234) (144140017193877892617) := rfl
  have hInt35 : (144140017193877892617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (144140017193877892617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11013088950255785234 : Int) * 144140017193877892617 = (11013088950255785234 : Int) * 144140017193877892617 := rfl
  have hBridge38 : ((q11EdgeS004G032082P08AtanReduced - ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P08AtanReduced * ((q11EdgeS004G032082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P08AtanDown_exact : rdn q11EdgeS004G032082P08AtanRatio = q11EdgeS004G032082P08AtanDown := by
  have hBridge1 : q11EdgeS004G032082P08AtanRatio = N3.frac (11013088950255785234) (144140017193877892617) := rfl
  have hInt2 : 0 < (144140017193877892617 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84008727029 : Int) * 144140017193877892617 ≤ (11013088950255785234 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141763063377077614691 rfl
  have hInt4 : (11013088950255785234 : Int) * 1099511627776 < ((84008727029 : Int)+1) * 144140017193877892617 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376953816800277925 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P08AtanRatio) = N3.frac (84008727029) 1099511627776 := root129_rdn_cert (84008727029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84008727029 : Int) * 1099511627776 = (84008727029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P08AtanRatio) = q11EdgeS004G032082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P08AtanUp_exact : rup q11EdgeS004G032082P08AtanRatio = q11EdgeS004G032082P08AtanUp := by
  have hBridge1 : q11EdgeS004G032082P08AtanRatio = N3.frac (11013088950255785234) (144140017193877892617) := rfl
  have hInt2 : 0 < (144140017193877892617 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84008727030 : Int)-1) * 144140017193877892617 < (11013088950255785234 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141763063377077614690 rfl
  have hInt4 : (11013088950255785234 : Int) * 1099511627776 ≤ (84008727030 : Int) * 144140017193877892617 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376953816800277926 rfl
  have hBridge5 : (rup q11EdgeS004G032082P08AtanRatio) = N3.frac (84008727030) 1099511627776 := root129_rup_cert (84008727030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P08AtanUp = N3.frac (42004363515) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84008727030 : Int) * 549755813888 = (42004363515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P08AtanRatio) = q11EdgeS004G032082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P08AtanH0 : Rat := ((8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G032082P08AtanH1 : Rat := ((2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G032082P08AtanH2 : Rat := ((1219342410818729241901107393826600257208018256062596735193190716278483665293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G032082P08AtanH3 : Rat := ((144034839597938026525946922798084987542416685198095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G032082P08AtanH4 : Rat := ((13234666819807623605266367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P08AtanP1 : Rat := ((7057466217033035166841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082P08AtanP2 : Rat := ((49807829404562580236907723543242212705919281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082P08AtanP3 : Rat := ((351517073366445045638695905977559150773525991761244030516113761321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082P08AtanP4 : Rat := ((2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082P08AtanP5 : Rat := ((17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082P08AtanP6 : Rat := ((123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082P08AtanH6_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 6 0 = q11EdgeS004G032082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P08AtanH5_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 5 1 = q11EdgeS004G032082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7057466217033035166841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH6)) = q11EdgeS004G032082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P08AtanDown ^ 2) 5 0 q11EdgeS004G032082P08AtanH6 q11EdgeS004G032082P08AtanH5 q11EdgeS004G032082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f338200c18c553d8 : q11EdgeS004G032082P08AtanH4 = N3.frac (13234666819807623605266367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanH4_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 4 2 = q11EdgeS004G032082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH4 = N3.frac (13234666819807623605266367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f338200c18c553d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7057466217033035166841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7057466217033035166841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH5) = N3.frac (-7057466217033035166841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7057466217033035166841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234666819807623605266367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH5)) = N3.frac (13234666819807623605266367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234666819807623605266367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234666819807623605266367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH5)) = q11EdgeS004G032082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P08AtanDown ^ 2) 4 1 q11EdgeS004G032082P08AtanH5 q11EdgeS004G032082P08AtanH4 q11EdgeS004G032082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68fafa7f081577c1 : q11EdgeS004G032082P08AtanH3 = N3.frac (144034839597938026525946922798084987542416685198095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanH3_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 3 3 = q11EdgeS004G032082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH3 = N3.frac (144034839597938026525946922798084987542416685198095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68fafa7f081577c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P08AtanH4 = N3.frac (13234666819807623605266367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f338200c18c553d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7057466217033035166841 : Int) * (13234666819807623605266367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93403213974480339459696520118147343360090936647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH4) = N3.frac (-93403213974480339459696520118147343360090936647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93403213974480339459696520118147343360090936647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144034839597938026525946922798084987542416685198095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH4)) = N3.frac (144034839597938026525946922798084987542416685198095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144034839597938026525946922798084987542416685198095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144034839597938026525946922798084987542416685198095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH4)) = q11EdgeS004G032082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P08AtanDown ^ 2) 3 2 q11EdgeS004G032082P08AtanH4 q11EdgeS004G032082P08AtanH3 q11EdgeS004G032082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a9958527e44afce0 : q11EdgeS004G032082P08AtanH2 = N3.frac (1219342410818729241901107393826600257208018256062596735193190716278483665293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanH2_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 2 4 = q11EdgeS004G032082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH2 = N3.frac (1219342410818729241901107393826600257208018256062596735193190716278483665293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9958527e44afce0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P08AtanH3 = N3.frac (144034839597938026525946922798084987542416685198095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68fafa7f081577c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7057466217033035166841 : Int) * (144034839597938026525946922798084987542416685198095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1016521014538219700023554837648454852085616894441440557016476243460367895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH3) = N3.frac (-1016521014538219700023554837648454852085616894441440557016476243460367895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1016521014538219700023554837648454852085616894441440557016476243460367895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219342410818729241901107393826600257208018256062596735193190716278483665293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH3)) = N3.frac (1219342410818729241901107393826600257208018256062596735193190716278483665293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219342410818729241901107393826600257208018256062596735193190716278483665293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219342410818729241901107393826600257208018256062596735193190716278483665293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH3)) = q11EdgeS004G032082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P08AtanDown ^ 2) 2 3 q11EdgeS004G032082P08AtanH3 q11EdgeS004G032082P08AtanH2 q11EdgeS004G032082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5c6e38dc8c64abdb : q11EdgeS004G032082P08AtanH1 = N3.frac (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanH1_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 1 5 = q11EdgeS004G032082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH1 = N3.frac (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c6e38dc8c64abdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P08AtanH2 = N3.frac (1219342410818729241901107393826600257208018256062596735193190716278483665293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9958527e44afce0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7057466217033035166841 : Int) * (1219342410818729241901107393826600257208018256062596735193190716278483665293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8605467871348798115564790170733954201986820016601712291852440191460239383471074909082447456149413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH2) = N3.frac (-8605467871348798115564790170733954201986820016601712291852440191460239383471074909082447456149413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8605467871348798115564790170733954201986820016601712291852440191460239383471074909082447456149413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH2)) = N3.frac (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH2)) = q11EdgeS004G032082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P08AtanDown ^ 2) 1 4 q11EdgeS004G032082P08AtanH2 q11EdgeS004G032082P08AtanH1 q11EdgeS004G032082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee259e4ed0b527e9 : q11EdgeS004G032082P08AtanH0 = N3.frac (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanH0_exact : hsum (-q11EdgeS004G032082P08AtanDown ^ 2) 0 6 = q11EdgeS004G032082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge8 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (-7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P08AtanH0 = N3.frac (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee259e4ed0b527e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P08AtanH1 = N3.frac (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c6e38dc8c64abdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7057466217033035166841 : Int) * (2458459558617302347050685280455098738164136903305332236996980616843203543893168760367438762955595867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17350495280883558167675794755815190002515941859264758735210684969188861204571373507182400873054296390455413898740915046147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH1) = N3.frac (-17350495280883558167675794755815190002515941859264758735210684969188861204571373507182400873054296390455413898740915046147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17350495280883558167675794755815190002515941859264758735210684969188861204571373507182400873054296390455413898740915046147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH1)) = N3.frac (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P08AtanDown ^ 2)) * q11EdgeS004G032082P08AtanH1)) = q11EdgeS004G032082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P08AtanDown ^ 2) 0 5 q11EdgeS004G032082P08AtanH1 q11EdgeS004G032082P08AtanH0 q11EdgeS004G032082P08AtanH1_exact hBridge33
theorem q11EdgeS004G032082P08AtanP0_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bef39152be1d9cb3 : q11EdgeS004G032082P08AtanP1 = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanP1_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP1 = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bef39152be1d9cb3
  have hBridge2 : q11EdgeS004G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge10 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7057466217033035166841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08AtanP0 * (q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7057466217033035166841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7057466217033035166841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P08AtanP0 * (q11EdgeS004G032082P08AtanDown ^ 2)) = q11EdgeS004G032082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08AtanDown ^ 2) 0 q11EdgeS004G032082P08AtanP0 q11EdgeS004G032082P08AtanP1 q11EdgeS004G032082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_59c0bfc7996ffb47 : q11EdgeS004G032082P08AtanP2 = N3.frac (49807829404562580236907723543242212705919281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanP2_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP2 = N3.frac (49807829404562580236907723543242212705919281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59c0bfc7996ffb47
  have hBridge2 : q11EdgeS004G032082P08AtanP1 = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bef39152be1d9cb3
  have hBridge3 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge10 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7057466217033035166841 : Int) * (7057466217033035166841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (49807829404562580236907723543242212705919281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08AtanP1 * (q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (49807829404562580236907723543242212705919281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49807829404562580236907723543242212705919281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (49807829404562580236907723543242212705919281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P08AtanP1 * (q11EdgeS004G032082P08AtanDown ^ 2)) = q11EdgeS004G032082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08AtanDown ^ 2) 1 q11EdgeS004G032082P08AtanP1 q11EdgeS004G032082P08AtanP2 q11EdgeS004G032082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4115f303281a0b83 : q11EdgeS004G032082P08AtanP3 = N3.frac (351517073366445045638695905977559150773525991761244030516113761321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanP3_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP3 = N3.frac (351517073366445045638695905977559150773525991761244030516113761321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4115f303281a0b83
  have hBridge2 : q11EdgeS004G032082P08AtanP2 = N3.frac (49807829404562580236907723543242212705919281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59c0bfc7996ffb47
  have hBridge3 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge10 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49807829404562580236907723543242212705919281 : Int) * (7057466217033035166841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (351517073366445045638695905977559150773525991761244030516113761321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08AtanP2 * (q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (351517073366445045638695905977559150773525991761244030516113761321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351517073366445045638695905977559150773525991761244030516113761321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (351517073366445045638695905977559150773525991761244030516113761321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P08AtanP2 * (q11EdgeS004G032082P08AtanDown ^ 2)) = q11EdgeS004G032082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08AtanDown ^ 2) 2 q11EdgeS004G032082P08AtanP2 q11EdgeS004G032082P08AtanP3 q11EdgeS004G032082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68bc8105e696659d : q11EdgeS004G032082P08AtanP4 = N3.frac (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanP4_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP4 = N3.frac (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68bc8105e696659d
  have hBridge2 : q11EdgeS004G032082P08AtanP3 = N3.frac (351517073366445045638695905977559150773525991761244030516113761321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4115f303281a0b83
  have hBridge3 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge10 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351517073366445045638695905977559150773525991761244030516113761321 : Int) * (7057466217033035166841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08AtanP3 * (q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P08AtanP3 * (q11EdgeS004G032082P08AtanDown ^ 2)) = q11EdgeS004G032082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08AtanDown ^ 2) 3 q11EdgeS004G032082P08AtanP3 q11EdgeS004G032082P08AtanP4 q11EdgeS004G032082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a034a2f006be87b5 : q11EdgeS004G032082P08AtanP5 = N3.frac (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanP5_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP5 = N3.frac (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a034a2f006be87b5
  have hBridge2 : q11EdgeS004G032082P08AtanP4 = N3.frac (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68bc8105e696659d
  have hBridge3 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge10 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2480819869994008796148240093986564245363001420574149780604072632637573906101175287556961 : Int) * (7057466217033035166841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08AtanP4 * (q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P08AtanP4 * (q11EdgeS004G032082P08AtanDown ^ 2)) = q11EdgeS004G032082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08AtanDown ^ 2) 4 q11EdgeS004G032082P08AtanP4 q11EdgeS004G032082P08AtanP5 q11EdgeS004G032082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90f9642abb26e1d6 : q11EdgeS004G032082P08AtanP6 = N3.frac (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanP6_exact : (q11EdgeS004G032082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P08AtanP6 = N3.frac (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90f9642abb26e1d6
  have hBridge2 : q11EdgeS004G032082P08AtanP5 = N3.frac (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a034a2f006be87b5
  have hBridge3 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84008727029 : Int) * (84008727029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7057466217033035166841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P08AtanDown ^ 2) = (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanDown) := pow_two q11EdgeS004G032082P08AtanDown
  have hBridge10 : (q11EdgeS004G032082P08AtanDown ^ 2) = N3.frac (7057466217033035166841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17508302423027003369524764197566260683222853098083002832648391505467908532333039131802033114137167357925930201 : Int) * (7057466217033035166841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P08AtanP5 * (q11EdgeS004G032082P08AtanDown ^ 2)) = N3.frac (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P08AtanP5 * (q11EdgeS004G032082P08AtanDown ^ 2)) = q11EdgeS004G032082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P08AtanDown ^ 2) 5 q11EdgeS004G032082P08AtanP5 q11EdgeS004G032082P08AtanP6 q11EdgeS004G032082P08AtanP5_exact hBridge19
def q11EdgeS004G032082P08AtanSeries : QI := ⟨((11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051 : Rat) / (45045 * 2 ^ 520)), ((11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G032082P08AtanShifted : QI := ⟨((7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G032082P08AtanPositive : QI := ⟨((7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G032082P08AtanValue : QI := ⟨((148407939795 : Rat) / 274877906944), ((296815879591 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_09f2e4b51ff17f38 : q11EdgeS004G032082P08AtanSeries.lo = N3.frac (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dcbb4c210cf58d3 : q11EdgeS004G032082P08AtanSeries.hi = N3.frac (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanSeries_exact : atser q11EdgeS004G032082P08AtanRatio = q11EdgeS004G032082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P08AtanRatio q11EdgeS004G032082P08AtanDown q11EdgeS004G032082P08AtanUp q11EdgeS004G032082P08AtanH0 q11EdgeS004G032082P08AtanP6 q11EdgeS004G032082P08AtanSeries
    q11EdgeS004G032082P08AtanDown_exact q11EdgeS004G032082P08AtanUp_exact q11EdgeS004G032082P08AtanH0_exact q11EdgeS004G032082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P08AtanDown = N3.frac (84008727029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P08AtanUp = N3.frac (42004363515) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082P08AtanH0 = N3.frac (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee259e4ed0b527e9
  have hBridge7 : q11EdgeS004G032082P08AtanP6 = N3.frac (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90f9642abb26e1d6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84008727029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84008727029 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (84008727029 : Int) * (8930145332290254704990084136234620954549914630293994713223023985444155149083783365884538748242623289534949076986829149501693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (750210141549670506908394902352677519670067193731621655881122158791097699242904356235165046832687893393419569364002035848747958610360097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanH0) = N3.frac (750210141549670506908394902352677519670067193731621655881122158791097699242904356235165046832687893393419569364002035848747958610360097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84008727029 : Int) * (123564252868110708850813572285775518151008409329897345555010533425072350459859895387768808425634025685545927701285741884910155665041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) = N3.frac (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) / (13 : Rat)) = N3.frac (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((750210141549670506908394902352677519670067193731621655881122158791097699242904356235165046832687893393419569364002035848747958610360097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanH0) - ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) / (13 : Rat))) = N3.frac (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((750210141549670506908394902352677519670067193731621655881122158791097699242904356235165046832687893393419569364002035848747958610360097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10380475589739442878799691678724075083919100260478842911322566405726583514357792573215565932389684110071402431099883342339169201454327327093189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11790329333329886998064219483276565346971920223662411849825107167372697718740660624605894043729133668375485924575617037251027126696643102410825083101082266067821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanH0) + ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) / (13 : Rat))) = N3.frac (11790329333329886998064219483276565346971920223662411849825107167372697718740660624605894043729133668375485924575617037251027126696643102410825083101082266067821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42004363515 : Int) * 1099511627776 - (84008727029 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G032082P08AtanUp - q11EdgeS004G032082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11790329333329886998064219483276565346971920223662411849825107167372697718740660624605894043729133668375485924575617037251027126696643102410825083101082266067821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanH0) + ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P08AtanUp - q11EdgeS004G032082P08AtanDown)) = N3.frac (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082P08AtanSeries.lo = N3.frac (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09f2e4b51ff17f38
  have hBridge52 : q11EdgeS004G032082P08AtanSeries.hi = N3.frac (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dcbb4c210cf58d3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanH0) - ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) / (13 : Rat))) = q11EdgeS004G032082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanH0) + ((q11EdgeS004G032082P08AtanDown * q11EdgeS004G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P08AtanUp - q11EdgeS004G032082P08AtanDown)) = q11EdgeS004G032082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57555de823a85fb9 : q11EdgeS004G032082P08AtanShifted.lo = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f474c973fc40685 : q11EdgeS004G032082P08AtanShifted.hi = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanShifted_exact : atanS q11EdgeS004G032082P08AtanReduced = q11EdgeS004G032082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P08AtanReduced q11EdgeS004G032082P08AtanRatio q11EdgeS004G032082P08AtanIndex q11EdgeS004G032082P08AtanSeries q11EdgeS004G032082P08AtanShifted
    q11EdgeS004G032082P08AtanIndex_exact q11EdgeS004G032082P08AtanRatio_exact q11EdgeS004G032082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P08AtanSeries.lo = N3.frac (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09f2e4b51ff17f38
  have hBridge9 : q11EdgeS004G032082P08AtanSeries.hi = N3.frac (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dcbb4c210cf58d3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11790329333329815061368382588937415265108586665822080290460302048991322253355468939382139544226601284503574464064734242432179604505080691968259004612705510268051 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G032082P08AtanSeries.lo) = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11790329333470506161513203353339149394187953399904857453161450792863148443986985494581030386087452856787980920416511441363390888024968556475298623912704107045741 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G032082P08AtanSeries.hi) = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P08AtanShifted.lo = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57555de823a85fb9
  have hBridge21 : q11EdgeS004G032082P08AtanShifted.hi = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f474c973fc40685
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G032082P08AtanSeries.lo) = q11EdgeS004G032082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G032082P08AtanSeries.hi) = q11EdgeS004G032082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_395df4d2aaacfeb7 : q11EdgeS004G032082P08AtanPositive.lo = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5faa62a8e3c66df : q11EdgeS004G032082P08AtanPositive.hi = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P08AtanPositive_exact : atanP q11EdgeS004G032082P08AtanMagnitude = q11EdgeS004G032082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P08AtanMagnitude q11EdgeS004G032082P08AtanReduced q11EdgeS004G032082P08AtanShifted q11EdgeS004G032082P08AtanPositive
    q11EdgeS004G032082P08AtanReduced_exact q11EdgeS004G032082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P08AtanMagnitude = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hInt5 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (33233239018877892617 : Int) * 1 ≤ (1 : Int) * 55453389087500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22220150068622107383 rfl
  have hBridge8 : q11EdgeS004G032082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P08AtanShifted.lo = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57555de823a85fb9
  have hBridge10 : q11EdgeS004G032082P08AtanShifted.hi = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f474c973fc40685
  have hBridge11 : q11EdgeS004G032082P08AtanPositive.lo = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_395df4d2aaacfeb7
  have hBridge12 : q11EdgeS004G032082P08AtanPositive.hi = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5faa62a8e3c66df
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G032082P08AtanShifted.lo = q11EdgeS004G032082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G032082P08AtanShifted.hi = q11EdgeS004G032082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G032082P08AtanValue_exact : atanI q11EdgeS004G032082P08AtanArgument = q11EdgeS004G032082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P08AtanArgument q11EdgeS004G032082P08AtanMagnitude q11EdgeS004G032082P08AtanPositive q11EdgeS004G032082P08AtanValue
    q11EdgeS004G032082P08AtanMagnitude_exact q11EdgeS004G032082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P08AtanArgument = N3.frac (33233239018877892617) (55453389087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt7 : (0 : Int) * 55453389087500000000 ≤ (33233239018877892617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33233239018877892617 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P08AtanPositive.lo = N3.frac (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_395df4d2aaacfeb7
  have hBridge10 : q11EdgeS004G032082P08AtanPositive.hi = N3.frac (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5faa62a8e3c66df
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (593631759180 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3497375500445379965070744453911386162600510933803377794641267051529973714146132687749532705526583950328847888170549567790097960737062882678967817039759109924392176848667148288 rfl
  have hInt13 : (7960891854541168645915254286552811120151616376932760019838464114257735119211491753222462956392606955513337890447901934868039583007380028078893170795749090582990394677767100963 : Int) * 1099511627776 < ((593631759180 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11247612492822791088403668535448534218559353162597607549586218916059060971758723844722157425355451325557321180482044772070921171373877870329750535486585082075607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P08AtanPositive.lo) = N3.frac (593631759180) 1099511627776 := root129_rdn_cert (593631759180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((593631759182 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 700983725187010489388694112600025520699213135935441502268193965949226429625702080098809218019124425687754545398558100860605693525094604387872316869806589446031576263406125055 rfl
  have hInt17 : (1592178370910917198961100958966560945847054663379984770718736134932298515135530378813331039578099586306798452835112895998145717193768838793958960607108234385670777501078220281 : Int) * 1099511627776 ≤ (593631759182 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2248013873466623721306188485271958555532759683344755566577303227568580507555269226395528808157282629489479268331960767111598132897093546213871353635462248953968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS004G032082P08AtanPositive.hi) = N3.frac (593631759182) 1099511627776 := root129_rup_cert (593631759182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P08AtanValue.lo = N3.frac (148407939795) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G032082P08AtanValue.hi = N3.frac (296815879591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (593631759180 : Int) * 274877906944 = (148407939795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P08AtanPositive.lo) = q11EdgeS004G032082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (593631759182 : Int) * 549755813888 = (296815879591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P08AtanPositive.hi) = q11EdgeS004G032082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P08 : EV := ⟨⟨((8386832883 : Rat) / 1099511627776), ((4193416443 : Rat) / 549755813888)⟩, ⟨((61775709641 : Rat) / 549755813888), ((247102838567 : Rat) / 2199023255552)⟩, ⟨((148407939795 : Rat) / 274877906944), ((296815879591 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G032082P08AtU_exact : edge q11EdgeS004G032082P08U q11EdgeS004G032082Y = q11EdgeS004G032082P08 := by
  refine q11Edge082_exact q11EdgeS004G032082P08U q11EdgeS004G032082Y q11EdgeS004G032082P08LogArgument q11EdgeS004G032082P08AtanArgument q11EdgeS004G032082P08LogValue q11EdgeS004G032082P08AtanValue q11EdgeS004G032082P08
    q11EdgeS004G032082P08LogArgument_exact q11EdgeS004G032082P08AtanArgument_exact q11EdgeS004G032082P08LogValue_exact q11EdgeS004G032082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P08U = N3.frac (232632673132145248319) (404445669809923405000) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (404445669809923405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404445669809923404999 rfl
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (232632673132145248319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232632673132145248319 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P08LogValue.lo = N3.frac (61775709641) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G032082P08LogValue.hi = N3.frac (247102838567) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (61775709641 : Int) * (549755813888 : Int) = (61775709641 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) = N3.frac (61775709641) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (247102838567 : Int) * (2199023255552 : Int) = (247102838567 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) = N3.frac (247102838567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P08AtanValue.lo = N3.frac (148407939795) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G032082P08AtanValue.hi = N3.frac (296815879591) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((61775709641 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-487980104247 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) - (1 : Rat)) = N3.frac (-487980104247) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (222346358379831751774715248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (232632673132145248319 : Int) * (-487980104247 : Int) * (222346358379831751774715248640000 : Int) = (-113520116086282514281451321510793 : Int) * 404445669809923405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) - (1 : Rat))) = N3.frac (-113520116086282514281451321510793) (222346358379831751774715248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (694832369936974224295985152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (148407939795 : Int) * (694832369936974224295985152 : Int) = (360050391274280436933984375 : Int) * 80889133961984681 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.lo) = N3.frac (360050391274280436933984375) (694832369936974224295985152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (222346358379831751774715248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (694832369936974224295985152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (222346358379831751774715248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-113520116086282514281451321510793 : Int) * 694832369936974224295985152 + (360050391274280436933984375 : Int) * 222346358379831751774715248640000) * (222346358379831751774715248640000 : Int) = (1696009121487225537423678489207 : Int) * 222346358379831751774715248640000 * 694832369936974224295985152 := rfl
  have hBridge57 : ((q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.lo)) = N3.frac (1696009121487225537423678489207) (222346358379831751774715248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((247102838567 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1951920416985 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1951920416985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (232632673132145248319 : Int) * (-1951920416985 : Int) * (177877086703865401419772198912000 : Int) = (-90816092868886431821281770059643 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) - (1 : Rat))) = N3.frac (-90816092868886431821281770059643) (177877086703865401419772198912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (296815879591 : Int) * (1389664739873948448591970304 : Int) = (720100782550986959640546875 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.hi) = N3.frac (720100782550986959640546875) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-90816092868886431821281770059643 : Int) * 1389664739873948448591970304 + (720100782550986959640546875 : Int) * 177877086703865401419772198912000) * (177877086703865401419772198912000 : Int) = (1356807297639899012708229940357 : Int) * 177877086703865401419772198912000 * 1389664739873948448591970304 := rfl
  have hBridge77 : ((q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.hi)) = N3.frac (1356807297639899012708229940357) (177877086703865401419772198912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (222346358379831751774715248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (8386832883 : Int) * 222346358379831751774715248640000 ≤ (1696009121487225537423678489207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14087548851069685778191988293632 rfl
  have hInt80 : (1696009121487225537423678489207 : Int) * 1099511627776 < ((8386832883 : Int)+1) * 222346358379831751774715248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208258809528762065996523260346367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.lo))) = N3.frac (8386832883) 1099511627776 := root129_rdn_cert (8386832883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (177877086703865401419772198912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((8386832886 : Int)-1) * 177877086703865401419772198912000 < (1356807297639899012708229940357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150426481306010044829701643436031 rfl
  have hInt84 : (1356807297639899012708229940357 : Int) * 1099511627776 ≤ (8386832886 : Int) * 177877086703865401419772198912000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27450605397855356590070555475968 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.hi))) = N3.frac (8386832886) 1099511627776 := root129_rup_cert (8386832886 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P08.g.lo = N3.frac (8386832883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8386832883 : Int) * 1099511627776 = (8386832883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.lo))) = q11EdgeS004G032082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P08.g.hi = N3.frac (4193416443) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8386832886 : Int) * 549755813888 = (4193416443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P08AtanValue.hi))) = q11EdgeS004G032082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P08.l.lo = N3.frac (61775709641) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (61775709641 : Int) * 549755813888 = (61775709641 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.lo) = q11EdgeS004G032082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P08.l.hi = N3.frac (247102838567) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (247102838567 : Int) * 2199023255552 = (247102838567 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P08LogValue.hi) = q11EdgeS004G032082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P08.a.lo = N3.frac (148407939795) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (148407939795 : Int) * 274877906944 = (148407939795 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G032082P08AtanValue.lo = q11EdgeS004G032082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P08.a.hi = N3.frac (296815879591) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (296815879591 : Int) * 549755813888 = (296815879591 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G032082P08AtanValue.hi = q11EdgeS004G032082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P08_exact : edge (q11EdgeS004G032082X - pinnedEdge 8) q11EdgeS004G032082Y = q11EdgeS004G032082P08 := by
  rw [q11EdgeS004G032082P08U_exact]
  exact q11EdgeS004G032082P08AtU_exact

end Li2Lean.P0.Q11Data
end
