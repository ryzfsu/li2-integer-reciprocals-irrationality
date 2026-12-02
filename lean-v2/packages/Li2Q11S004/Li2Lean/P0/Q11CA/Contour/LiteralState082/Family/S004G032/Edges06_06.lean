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
def q11EdgeS004G032082P06U : Rat := ((333744090584626099569 : Rat) / 404445669809923405000)
def q11EdgeS004G032082P06LogArgument : Rat := ((262063957703352651573754520717262301985761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082P06AtanArgument : Rat := ((333744090584626099569 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082P06U_exact : q11EdgeS004G032082X - pinnedEdge 6 = q11EdgeS004G032082P06U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (32 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (333744090584626099569 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 6) = N3.frac (333744090584626099569) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P06U = N3.frac (333744090584626099569) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (333744090584626099569 : Int) * 404445669809923405000 = (333744090584626099569 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 6) = q11EdgeS004G032082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P06LogArgument_exact : q11EdgeS004G032082P06U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P06LogArgument := by
  have hBridge1 : q11EdgeS004G032082P06U = N3.frac (333744090584626099569) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (333744090584626099569 : Int) * (333744090584626099569 : Int) * (163576299827997588403941811966794025000000 : Int) = (111385118000159111523598270717262301985761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082P06U * q11EdgeS004G032082P06U) = N3.frac (111385118000159111523598270717262301985761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06U ^ 2) = (q11EdgeS004G032082P06U * q11EdgeS004G032082P06U) := pow_two q11EdgeS004G032082P06U
  have hBridge8 : (q11EdgeS004G032082P06U ^ 2) = N3.frac (111385118000159111523598270717262301985761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((111385118000159111523598270717262301985761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (262063957703352651573754520717262301985761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P06U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (262063957703352651573754520717262301985761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P06LogArgument = N3.frac (262063957703352651573754520717262301985761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262063957703352651573754520717262301985761 : Int) * 163576299827997588403941811966794025000000 = (262063957703352651573754520717262301985761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P06U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P06AtanArgument_exact : q11EdgeS004G032082P06U / q11EdgeS004G032082Y = q11EdgeS004G032082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P06U = N3.frac (333744090584626099569) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (333744090584626099569 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (333744090584626099569 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P06U / q11EdgeS004G032082Y) = N3.frac (333744090584626099569) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P06AtanArgument = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333744090584626099569 : Int) * 388173723612500000000 = (333744090584626099569 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P06U / q11EdgeS004G032082Y) = q11EdgeS004G032082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P06LogK : Int := 1
def q11EdgeS004G032082P06LogDown : Rat := ((440379151837 : Rat) / 549755813888)
def q11EdgeS004G032082P06LogUp : Rat := ((880758303675 : Rat) / 1099511627776)
def q11EdgeS004G032082P06LogY : Rat := ((-109376662051 : Rat) / 990134965725)
theorem q11EdgeS004G032082P06LogK_exact : logRed q11EdgeS004G032082P06LogArgument = q11EdgeS004G032082P06LogK := by
  have hBridge1 : q11EdgeS004G032082P06LogArgument = N3.frac (262063957703352651573754520717262301985761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (80069926417997027797651013838148558975841 : Int) * 262063957703352651573754520717262301985761 + (-128279230134077302867543040700377821344349 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P06LogArgument.num = (262063957703352651573754520717262301985761 : Int) ∧ q11EdgeS004G032082P06LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (80069926417997027797651013838148558975841) (-128279230134077302867543040700377821344349) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 262063957703352651573754520717262301985761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (262063957703352651573754520717262301985761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 262063957703352651573754520717262301985761 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (262063957703352651573754520717262301985761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (262063957703352651573754520717262301985761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P06LogArgument / pow2z (1 : Int)) = N3.frac (262063957703352651573754520717262301985761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (262063957703352651573754520717262301985761 : Int) * 3 ≤ (4 : Int) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522418525513922752510270933582565294042717 rfl
  have hBridge42 : (q11EdgeS004G032082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (327152599655995176807883623933588050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327152599655995176807883623933588049999999 rfl
  have hInt45 : (2 : Int) * 327152599655995176807883623933588050000000 ≤ (262063957703352651573754520717262301985761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131886673798067601105496314284610805957283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 262063957703352651573754520717262301985761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G032082P06LogDown_exact : rdn (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK) = q11EdgeS004G032082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogArgument = N3.frac (262063957703352651573754520717262301985761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327152599655995176807883623933588050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262063957703352651573754520717262301985761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (262063957703352651573754520717262301985761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK) = N3.frac (262063957703352651573754520717262301985761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (327152599655995176807883623933588050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (880758303674 : Int) * 327152599655995176807883623933588050000000 ≤ (262063957703352651573754520717262301985761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280540594787314387925030568407458584097536 rfl
  have hInt18 : (262063957703352651573754520717262301985761 : Int) * 1099511627776 < ((880758303674 : Int)+1) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46612004868680788882853055526129465902463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK)) = N3.frac (880758303674) 1099511627776 := root129_rdn_cert (880758303674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P06LogDown = N3.frac (440379151837) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880758303674 : Int) * 549755813888 = (440379151837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK)) = q11EdgeS004G032082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P06LogUp_exact : rup (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK) = q11EdgeS004G032082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogArgument = N3.frac (262063957703352651573754520717262301985761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327152599655995176807883623933588050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262063957703352651573754520717262301985761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (262063957703352651573754520717262301985761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK) = N3.frac (262063957703352651573754520717262301985761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (327152599655995176807883623933588050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((880758303675 : Int)-1) * 327152599655995176807883623933588050000000 < (262063957703352651573754520717262301985761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280540594787314387925030568407458584097535 rfl
  have hInt18 : (262063957703352651573754520717262301985761 : Int) * 1099511627776 ≤ (880758303675 : Int) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46612004868680788882853055526129465902464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK)) = N3.frac (880758303675) 1099511627776 := root129_rup_cert (880758303675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P06LogUp = N3.frac (880758303675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880758303675 : Int) * 1099511627776 = (880758303675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P06LogArgument / pow2z q11EdgeS004G032082P06LogK)) = q11EdgeS004G032082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P06LogY_exact : logCoordinate q11EdgeS004G032082P06LogDown = q11EdgeS004G032082P06LogY := by
  have hBridge1 : q11EdgeS004G032082P06LogDown = N3.frac (440379151837) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((440379151837 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-109376662051 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P06LogDown - (1 : Rat)) = N3.frac (-109376662051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((440379151837 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (990134965725 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P06LogDown + (1 : Rat)) = N3.frac (990134965725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-109376662051 : Int) * 549755813888 * (990134965725 : Int) = (-109376662051 : Int) * 549755813888 * (990134965725 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P06LogDown - (1 : Rat)) / (q11EdgeS004G032082P06LogDown + (1 : Rat))) = N3.frac (-109376662051) (990134965725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P06LogDown = ((q11EdgeS004G032082P06LogDown - (1 : Rat)) / (q11EdgeS004G032082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P06LogDown = N3.frac (-109376662051) (990134965725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt23 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-109376662051 : Int) * 990134965725 = (-109376662051 : Int) * 990134965725 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P06LogDown = q11EdgeS004G032082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P06LogH0 : Rat := ((7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348 : Rat) / 7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125)
def q11EdgeS004G032082P06LogH1 : Rat := ((2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423 : Rat) / 7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125)
def q11EdgeS004G032082P06LogH2 : Rat := ((1626483304235261177117533213142257481098044928540100378171118860336193248 : Rat) / 8061476656460894109793770011452150797978286668756493439588846096923828125)
def q11EdgeS004G032082P06LogH3 : Rat := ((1185962674052338800022402567867819391286638035823 : Rat) / 8222915089801929299259802955774020521573083203125)
def q11EdgeS004G032082P06LogH4 : Rat := ((134465543724401038818164 : Rat) / 1198226639318190685836875)
def q11EdgeS004G032082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P06LogP1 : Rat := ((11963254201418663526601 : Rat) / 980367250351246924775625)
def q11EdgeS004G032082P06LogP2 : Rat := ((143119451087761304788005056150107986234613201 : Rat) / 961119945561264463549847098726833567456594140625)
def q11EdgeS004G032082P06LogP3 : Rat := ((1712174374530393343307944375809671676416109782017264926703809259801 : Rat) / 942250518287636973871999092247653989374085454789720012419475517822265625)
def q11EdgeS004G032082P06LogP4 : Rat := ((20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401 : Rat) / 923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625)
def q11EdgeS004G032082P06LogP5 : Rat := ((245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001 : Rat) / 905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625)
def q11EdgeS004G032082P06LogP6 : Rat := ((2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601 : Rat) / 887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625)
theorem q11EdgeS004G032082P06LogH6_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 6 0 = q11EdgeS004G032082P06LogH6 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P06LogH5_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 5 1 = q11EdgeS004G032082P06LogH5 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11963254201418663526601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 980367250351246924775625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH6)) = q11EdgeS004G032082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 5 0 q11EdgeS004G032082P06LogH6 q11EdgeS004G032082P06LogH5 q11EdgeS004G032082P06LogH6_exact hBridge32
theorem q11EdgeS004G032082P06LogH4_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 4 2 = q11EdgeS004G032082P06LogH4 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH4 = N3.frac (134465543724401038818164) (1198226639318190685836875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10784039753863716172531875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11963254201418663526601 : Int) * (1 : Int) * (10784039753863716172531875 : Int) = (11963254201418663526601 : Int) * 980367250351246924775625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH5) = N3.frac (11963254201418663526601) (10784039753863716172531875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10784039753863716172531875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1198226639318190685836875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10784039753863716172531875 + (11963254201418663526601 : Int) * 9) * (1198226639318190685836875 : Int) = (134465543724401038818164 : Int) * 9 * 10784039753863716172531875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH5)) = N3.frac (134465543724401038818164) (1198226639318190685836875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1198226639318190685836875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1198226639318190685836875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134465543724401038818164 : Int) * 1198226639318190685836875 = (134465543724401038818164 : Int) * 1198226639318190685836875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH5)) = q11EdgeS004G032082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 4 1 q11EdgeS004G032082P06LogH5 q11EdgeS004G032082P06LogH4 q11EdgeS004G032082P06LogH5_exact hBridge32
theorem q11EdgeS004G032082P06LogH3_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 3 3 = q11EdgeS004G032082P06LogH3 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH3 = N3.frac (1185962674052338800022402567867819391286638035823) (8222915089801929299259802955774020521573083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P06LogH4 = N3.frac (134465543724401038818164) (1198226639318190685836875) := rfl
  have hInt19 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1198226639318190685836875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1174702155685989899894257565110574360224726171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11963254201418663526601 : Int) * (134465543724401038818164 : Int) * (1174702155685989899894257565110574360224726171875 : Int) = (1608645480906985732592143251035004437415980564 : Int) * 980367250351246924775625 * 1198226639318190685836875 := rfl
  have hBridge23 : ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH4) = N3.frac (1608645480906985732592143251035004437415980564) (1174702155685989899894257565110574360224726171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1174702155685989899894257565110574360224726171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8222915089801929299259802955774020521573083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1174702155685989899894257565110574360224726171875 + (1608645480906985732592143251035004437415980564 : Int) * 7) * (8222915089801929299259802955774020521573083203125 : Int) = (1185962674052338800022402567867819391286638035823 : Int) * 7 * 1174702155685989899894257565110574360224726171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH4)) = N3.frac (1185962674052338800022402567867819391286638035823) (8222915089801929299259802955774020521573083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8222915089801929299259802955774020521573083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8222915089801929299259802955774020521573083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1185962674052338800022402567867819391286638035823 : Int) * 8222915089801929299259802955774020521573083203125 = (1185962674052338800022402567867819391286638035823 : Int) * 8222915089801929299259802955774020521573083203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH4)) = q11EdgeS004G032082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 3 2 q11EdgeS004G032082P06LogH4 q11EdgeS004G032082P06LogH3 q11EdgeS004G032082P06LogH4_exact hBridge32
theorem q11EdgeS004G032082P06LogH2_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 2 4 = q11EdgeS004G032082P06LogH2 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH2 = N3.frac (1626483304235261177117533213142257481098044928540100378171118860336193248) (8061476656460894109793770011452150797978286668756493439588846096923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P06LogH3 = N3.frac (1185962674052338800022402567867819391286638035823) (8222915089801929299259802955774020521573083203125) := rfl
  have hInt19 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8222915089801929299259802955774020521573083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11963254201418663526601 : Int) * (1185962674052338800022402567867819391286638035823 : Int) * (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) = (14187972943082355158779210851827321502387594788801690253349640951427623 : Int) * 980367250351246924775625 * 8222915089801929299259802955774020521573083203125 := rfl
  have hBridge23 : ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH3) = N3.frac (14187972943082355158779210851827321502387594788801690253349640951427623) (8061476656460894109793770011452150797978286668756493439588846096923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8061476656460894109793770011452150797978286668756493439588846096923828125 + (14187972943082355158779210851827321502387594788801690253349640951427623 : Int) * 5) * (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) = (1626483304235261177117533213142257481098044928540100378171118860336193248 : Int) * 5 * 8061476656460894109793770011452150797978286668756493439588846096923828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH3)) = N3.frac (1626483304235261177117533213142257481098044928540100378171118860336193248) (8061476656460894109793770011452150797978286668756493439588846096923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1626483304235261177117533213142257481098044928540100378171118860336193248 : Int) * 8061476656460894109793770011452150797978286668756493439588846096923828125 = (1626483304235261177117533213142257481098044928540100378171118860336193248 : Int) * 8061476656460894109793770011452150797978286668756493439588846096923828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH3)) = q11EdgeS004G032082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 2 3 q11EdgeS004G032082P06LogH3 q11EdgeS004G032082P06LogH2 q11EdgeS004G032082P06LogH3_exact hBridge32
theorem q11EdgeS004G032082P06LogH1_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 1 5 = q11EdgeS004G032082P06LogH1 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH1 = N3.frac (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423) (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P06LogH2 = N3.frac (1626483304235261177117533213142257481098044928540100378171118860336193248) (8061476656460894109793770011452150797978286668756493439588846096923828125) := rfl
  have hInt19 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8061476656460894109793770011452150797978286668756493439588846096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11963254201418663526601 : Int) * (1626483304235261177117533213142257481098044928540100378171118860336193248 : Int) * (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) = (19458033222929798605592315926669469160253748601978983233746267861558950527198129493687124590048 : Int) * 980367250351246924775625 * 8061476656460894109793770011452150797978286668756493439588846096923828125 := rfl
  have hBridge23 : ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH2) = N3.frac (19458033222929798605592315926669469160253748601978983233746267861558950527198129493687124590048) (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 + (19458033222929798605592315926669469160253748601978983233746267861558950527198129493687124590048 : Int) * 3) * (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) = (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423 : Int) * 3 * 7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH2)) = N3.frac (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423) (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423 : Int) * 7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 = (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423 : Int) * 7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH2)) = q11EdgeS004G032082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 1 4 q11EdgeS004G032082P06LogH2 q11EdgeS004G032082P06LogH1 q11EdgeS004G032082P06LogH2_exact hBridge32
theorem q11EdgeS004G032082P06LogH0_exact : hsum (q11EdgeS004G032082P06LogY ^ 2) 0 6 = q11EdgeS004G032082P06LogH0 := by
  have hBridge1 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt2 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge6 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge8 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P06LogH0 = N3.frac (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348) (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P06LogH1 = N3.frac (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423) (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125) := rfl
  have hInt19 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11963254201418663526601 : Int) * (2653860601044706590502956645020694325558281771024331472195610268478380310098499961206181021074423 : Int) * (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) = (31748808985427545745987709152507961725493747240512413012379747828460529493974089511448500094973701924363236035261226223 : Int) * 980367250351246924775625 * 7903207703465330375692092987282074569194084067267057466885592001850464078713905495137481689453125 := rfl
  have hBridge23 : ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH1) = N3.frac (31748808985427545745987709152507961725493747240512413012379747828460529493974089511448500094973701924363236035261226223) (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 + (31748808985427545745987709152507961725493747240512413012379747828460529493974089511448500094973701924363236035261226223 : Int) * 1) * (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) = (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348 : Int) * 1 * 7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH1)) = N3.frac (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348) (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348 : Int) * 7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 = (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348 : Int) * 7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P06LogY ^ 2) * q11EdgeS004G032082P06LogH1)) = q11EdgeS004G032082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 0 5 q11EdgeS004G032082P06LogH1 q11EdgeS004G032082P06LogH0 q11EdgeS004G032082P06LogH1_exact hBridge32
theorem q11EdgeS004G032082P06LogP0_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P06LogP0 := by
  have hBridge1 : q11EdgeS004G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P06LogP1_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P06LogP1 := by
  have hBridge1 : q11EdgeS004G032082P06LogP1 = N3.frac (11963254201418663526601) (980367250351246924775625) := rfl
  have hBridge2 : q11EdgeS004G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt4 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge8 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge10 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11963254201418663526601 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 1 * 980367250351246924775625 := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogP0 * (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11963254201418663526601 : Int) * 980367250351246924775625 = (11963254201418663526601 : Int) * 980367250351246924775625 := rfl
  have hBridge19 : (q11EdgeS004G032082P06LogP0 * (q11EdgeS004G032082P06LogY ^ 2)) = q11EdgeS004G032082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 0 q11EdgeS004G032082P06LogP0 q11EdgeS004G032082P06LogP1 q11EdgeS004G032082P06LogP0_exact hBridge19
theorem q11EdgeS004G032082P06LogP2_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P06LogP2 := by
  have hBridge1 : q11EdgeS004G032082P06LogP2 = N3.frac (143119451087761304788005056150107986234613201) (961119945561264463549847098726833567456594140625) := rfl
  have hBridge2 : q11EdgeS004G032082P06LogP1 = N3.frac (11963254201418663526601) (980367250351246924775625) := rfl
  have hBridge3 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt4 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge8 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge10 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge9.trans hBridge8
  have hInt11 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (961119945561264463549847098726833567456594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11963254201418663526601 : Int) * (11963254201418663526601 : Int) * (961119945561264463549847098726833567456594140625 : Int) = (143119451087761304788005056150107986234613201 : Int) * 980367250351246924775625 * 980367250351246924775625 := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogP1 * (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (143119451087761304788005056150107986234613201) (961119945561264463549847098726833567456594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (961119945561264463549847098726833567456594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961119945561264463549847098726833567456594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143119451087761304788005056150107986234613201 : Int) * 961119945561264463549847098726833567456594140625 = (143119451087761304788005056150107986234613201 : Int) * 961119945561264463549847098726833567456594140625 := rfl
  have hBridge19 : (q11EdgeS004G032082P06LogP1 * (q11EdgeS004G032082P06LogY ^ 2)) = q11EdgeS004G032082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 1 q11EdgeS004G032082P06LogP1 q11EdgeS004G032082P06LogP2 q11EdgeS004G032082P06LogP1_exact hBridge19
theorem q11EdgeS004G032082P06LogP3_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P06LogP3 := by
  have hBridge1 : q11EdgeS004G032082P06LogP3 = N3.frac (1712174374530393343307944375809671676416109782017264926703809259801) (942250518287636973871999092247653989374085454789720012419475517822265625) := rfl
  have hBridge2 : q11EdgeS004G032082P06LogP2 = N3.frac (143119451087761304788005056150107986234613201) (961119945561264463549847098726833567456594140625) := rfl
  have hBridge3 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt4 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge8 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge10 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge9.trans hBridge8
  have hInt11 : (961119945561264463549847098726833567456594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942250518287636973871999092247653989374085454789720012419475517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143119451087761304788005056150107986234613201 : Int) * (11963254201418663526601 : Int) * (942250518287636973871999092247653989374085454789720012419475517822265625 : Int) = (1712174374530393343307944375809671676416109782017264926703809259801 : Int) * 961119945561264463549847098726833567456594140625 * 980367250351246924775625 := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogP2 * (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (1712174374530393343307944375809671676416109782017264926703809259801) (942250518287636973871999092247653989374085454789720012419475517822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942250518287636973871999092247653989374085454789720012419475517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942250518287636973871999092247653989374085454789720012419475517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1712174374530393343307944375809671676416109782017264926703809259801 : Int) * 942250518287636973871999092247653989374085454789720012419475517822265625 = (1712174374530393343307944375809671676416109782017264926703809259801 : Int) * 942250518287636973871999092247653989374085454789720012419475517822265625 := rfl
  have hBridge19 : (q11EdgeS004G032082P06LogP2 * (q11EdgeS004G032082P06LogY ^ 2)) = q11EdgeS004G032082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 2 q11EdgeS004G032082P06LogP2 q11EdgeS004G032082P06LogP3 q11EdgeS004G032082P06LogP2_exact hBridge19
theorem q11EdgeS004G032082P06LogP4_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P06LogP4 := by
  have hBridge1 : q11EdgeS004G032082P06LogP4 = N3.frac (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401) (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625) := rfl
  have hBridge2 : q11EdgeS004G032082P06LogP3 = N3.frac (1712174374530393343307944375809671676416109782017264926703809259801) (942250518287636973871999092247653989374085454789720012419475517822265625) := rfl
  have hBridge3 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt4 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge8 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge10 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge9.trans hBridge8
  have hInt11 : (942250518287636973871999092247653989374085454789720012419475517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1712174374530393343307944375809671676416109782017264926703809259801 : Int) * (11963254201418663526601 : Int) * (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 : Int) = (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401 : Int) * 942250518287636973871999092247653989374085454789720012419475517822265625 * 980367250351246924775625 := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogP3 * (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401) (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401 : Int) * 923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 = (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401 : Int) * 923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 := rfl
  have hBridge19 : (q11EdgeS004G032082P06LogP3 * (q11EdgeS004G032082P06LogY ^ 2)) = q11EdgeS004G032082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 3 q11EdgeS004G032082P06LogP3 q11EdgeS004G032082P06LogP4 q11EdgeS004G032082P06LogP3_exact hBridge19
theorem q11EdgeS004G032082P06LogP5_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P06LogP5 := by
  have hBridge1 : q11EdgeS004G032082P06LogP5 = N3.frac (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001) (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625) := rfl
  have hBridge2 : q11EdgeS004G032082P06LogP4 = N3.frac (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401) (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625) := rfl
  have hBridge3 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt4 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge8 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge10 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge9.trans hBridge8
  have hInt11 : (923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20483177279662100528307956660948376354832158792607551130987824716099338237289726083466401 : Int) * (11963254201418663526601 : Int) * (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 : Int) = (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001 : Int) * 923751549755687965989984894617385339256451384485759963661952311904599697512014928003082275390625 * 980367250351246924775625 := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogP4 * (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001) (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001 : Int) * 905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 = (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001 : Int) * 905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 := rfl
  have hBridge19 : (q11EdgeS004G032082P06LogP4 * (q11EdgeS004G032082P06LogY ^ 2)) = q11EdgeS004G032082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 4 q11EdgeS004G032082P06LogP4 q11EdgeS004G032082P06LogP5 q11EdgeS004G032082P06LogP4_exact hBridge19
theorem q11EdgeS004G032082P06LogP6_exact : (q11EdgeS004G032082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P06LogP6 := by
  have hBridge1 : q11EdgeS004G032082P06LogP6 = N3.frac (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601) (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625) := rfl
  have hBridge2 : q11EdgeS004G032082P06LogP5 = N3.frac (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001) (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625) := rfl
  have hBridge3 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hInt4 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge8 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge10 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge9.trans hBridge8
  have hInt11 : (905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245045456649320935241661294586641390438115806027480406739671502839808829289012030989234742091889940121353233001 : Int) * (11963254201418663526601 : Int) * (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 : Int) = (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601 : Int) * 905615766841686874184098164014640154898967079791131659452317731783434765007166904048760598734370397313518619537353515625 * 980367250351246924775625 := rfl
  have hBridge15 : (q11EdgeS004G032082P06LogP5 * (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601) (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601 : Int) * 887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 = (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601 : Int) * 887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 := rfl
  have hBridge19 : (q11EdgeS004G032082P06LogP5 * (q11EdgeS004G032082P06LogY ^ 2)) = q11EdgeS004G032082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06LogY ^ 2) 5 q11EdgeS004G032082P06LogP5 q11EdgeS004G032082P06LogP6 q11EdgeS004G032082P06LogP5_exact hBridge19
def q11EdgeS004G032082P06LogPositive : QI := ⟨((259104885011 : Rat) / 549755813888), ((259104885013 : Rat) / 549755813888)⟩
theorem q11EdgeS004G032082P06LogPositive_exact : logPos q11EdgeS004G032082P06LogArgument q11EdgeS004G032082P06LogK = q11EdgeS004G032082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P06LogArgument q11EdgeS004G032082P06LogK q11EdgeS004G032082P06LogDown q11EdgeS004G032082P06LogUp q11EdgeS004G032082P06LogY q11EdgeS004G032082P06LogH0 q11EdgeS004G032082P06LogP6 q11EdgeS004G032082P06LogPositive
    q11EdgeS004G032082P06LogDown_exact q11EdgeS004G032082P06LogUp_exact q11EdgeS004G032082P06LogY_exact q11EdgeS004G032082P06LogH0_exact q11EdgeS004G032082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P06LogDown = N3.frac (440379151837) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P06LogUp = N3.frac (880758303675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P06LogY = N3.frac (-109376662051) (990134965725) := rfl
  have hBridge7 : q11EdgeS004G032082P06LogH0 = N3.frac (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348) (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125) := rfl
  have hBridge8 : q11EdgeS004G032082P06LogP6 = N3.frac (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601) (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (440379151837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440379151836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (990134965725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990134965724 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-109376662051 : Int) * 1 < (0 : Int) * 990134965725 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109376662050 rfl
  have hBridge16 : q11EdgeS004G032082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082P06LogY) = N3.frac (109376662051) (990134965725) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-109376662051) (990134965725))
  have hInt18 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-109376662051 : Int) * (7779794814186526358209938667944429286972212096564638832771098119753402407888624268595289178155698212273355869854841304348 : Int) * (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) = (-850927988217402033959532230993194948969226539513844679688875502884429422625043713073463996929753334823767705408770115771907232897748 : Int) * 990134965725 * 7748046005201098812463950958791921325246718349324126419758718371924941878394650179083840678060724510348992633819580078125 := rfl
  have hBridge22 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0) = N3.frac (-850927988217402033959532230993194948969226539513844679688875502884429422625043713073463996929753334823767705408770115771907232897748) (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-850927988217402033959532230993194948969226539513844679688875502884429422625043713073463996929753334823767705408770115771907232897748 : Int) * (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) = (-1701855976434804067919064461986389897938453079027689359377751005768858845250087426146927993859506669647535410817540231543814465795496 : Int) * 1 * 7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) = N3.frac (-1701855976434804067919064461986389897938453079027689359377751005768858845250087426146927993859506669647535410817540231543814465795496) (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (879077506255900848573908329223110404047588147861421935314139101897603008055043602021827472808302833156397524354911797411445444779118561728298664093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109376662051 : Int) * (2931541088798543657385410600382869634408876582047691821174668419112387166939840973714299670459024369976838852836505553633631514559601 : Int) * (879077506255900848573908329223110404047588147861421935314139101897603008055043602021827472808302833156397524354911797411445444779118561728298664093017578125 : Int) = (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * 990134965725 * 887836039213320499336422249470004600011105367694363307062614139959402157446764884091254096699982323166327471386008856536632885992527008056640625 := rfl
  have hBridge32 : ((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) = N3.frac (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651) (879077506255900848573908329223110404047588147861421935314139101897603008055043602021827472808302833156397524354911797411445444779118561728298664093017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (990134965725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-109376662051 : Int) * (-109376662051 : Int) * (980367250351246924775625 : Int) = (11963254201418663526601 : Int) * 990134965725 * 990134965725 := rfl
  have hBridge37 : (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) = N3.frac (11963254201418663526601) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082P06LogY ^ 2) = (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogY) := pow_two q11EdgeS004G032082P06LogY
  have hBridge39 : (q11EdgeS004G032082P06LogY ^ 2) = N3.frac (11963254201418663526601) (980367250351246924775625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 980367250351246924775625 - (11963254201418663526601 : Int) * 1) * (980367250351246924775625 : Int) = (968403996149828261249024 : Int) * 1 * 980367250351246924775625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2)) = N3.frac (968403996149828261249024) (980367250351246924775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (879077506255900848573908329223110404047588147861421935314139101897603008055043602021827472808302833156397524354911797411445444779118561728298664093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (980367250351246924775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (868350273510905909398171764085386613383341091164305429395341730927851027866554066457336695739602060801931231911150364096420422997770240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (968403996149828261249024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * 980367250351246924775625 * (868350273510905909398171764085386613383341091164305429395341730927851027866554066457336695739602060801931231911150364096420422997770240000000000000000000000 : Int) = (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * 879077506255900848573908329223110404047588147861421935314139101897603008055043602021827472808302833156397524354911797411445444779118561728298664093017578125 * (968403996149828261249024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))) = N3.frac (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651) (868350273510905909398171764085386613383341091164305429395341730927851027866554066457336695739602060801931231911150364096420422997770240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (868350273510905909398171764085386613383341091164305429395341730927851027866554066457336695739602060801931231911150364096420422997770240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * (434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 : Int) = (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * 1 * 868350273510905909398171764085386613383341091164305429395341730927851027866554066457336695739602060801931231911150364096420422997770240000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2)))) = N3.frac (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651) (434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G032082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G032082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((880758303675 : Int) * 549755813888 - (440379151837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G032082P06LogUp - q11EdgeS004G032082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (880758303674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440379151837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (880758303674 : Int) = (1 : Int) * 1099511627776 * (440379151837 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082P06LogUp - q11EdgeS004G032082P06LogDown) / q11EdgeS004G032082P06LogDown) = N3.frac (1) (880758303674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1701855976434804067919064461986389897938453079027689359377751005768858845250087426146927993859506669647535410817540231543814465795496 : Int) * 434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 - (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * 7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625) * (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 : Int) = (-1483275715610776882781783015980271165282723405007502430337886033908725137449844259434433893866291208677635562084137380969055478239635849171121471734428021739 : Int) * 7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 * 434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) = N3.frac (-1483275715610776882781783015980271165282723405007502430337886033908725137449844259434433893866291208677635562084137380969055478239635849171121471734428021739) (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1483275715610776882781783015980271165282723405007502430337886033908725137449844259434433893866291208677635562084137380969055478239635849171121471734428021739 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000) * (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 : Int) = (3151312271822794922764425621228478150396422665986525042545859750798998113048770517902786734730067222496208596245689114025445993382407408144641662247204473877 : Int) * 6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogK : Rat) * L2.lo)) = N3.frac (3151312271822794922764425621228478150396422665986525042545859750798998113048770517902786734730067222496208596245689114025445993382407408144641662247204473877) (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1701855976434804067919064461986389897938453079027689359377751005768858845250087426146927993859506669647535410817540231543814465795496 : Int) * 434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 + (320642178958138891234813585495950143212329615069198361889218433519238000546248306029631729281937376558129893903984990695570369235848764674401651 : Int) * 7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625) * (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) = (-7416378578004505518349361690651194534247240702982813390968773621812686048487258645088047230202892757078759454430734901184063702631061408993286648912282254441 : Int) * 7671611265795513144411332285381519908780056049976772489543365577955830129036904073090543701673016222523067229275227396488189697265625 * 434175136755452954699085882042693306691670545582152714697670865463925513933277033228668347869801030400965615955575182048210211498885120000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) = N3.frac (-7416378578004505518349361690651194534247240702982813390968773621812686048487258645088047230202892757078759454430734901184063702631061408993286648912282254441) (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (880758303674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7416378578004505518349361690651194534247240702982813390968773621812686048487258645088047230202892757078759454430734901184063702631061408993286648912282254441 : Int) * 880758303674 + (1 : Int) * 33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000) * (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) = (-7416378577966547902292023830630834447714437745924400693890338471141327160272240166952917032860285690248692322724785935910704608991647648993286648912282254441 : Int) * 33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 * 880758303674 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogUp - q11EdgeS004G032082P06LogDown) / q11EdgeS004G032082P06LogDown)) = N3.frac (-7416378577966547902292023830630834447714437745924400693890338471141327160272240166952917032860285690248692322724785935910704608991647648993286648912282254441) (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7416378577966547902292023830630834447714437745924400693890338471141327160272240166952917032860285690248692322724785935910704608991647648993286648912282254441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000) * (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Int) = (15756561359201311125472450840943082008193122221963024055143649084407114851252554376373908374694368797179135931710321218402677101547147926603241207281294377879 : Int) * 33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogUp - q11EdgeS004G032082P06LogDown) / q11EdgeS004G032082P06LogDown)) + ((q11EdgeS004G032082P06LogK : Rat) * L2.hi)) = N3.frac (15756561359201311125472450840943082008193122221963024055143649084407114851252554376373908374694368797179135931710321218402677101547147926603241207281294377879) (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (518209770022 : Int) * 6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 ≤ (3151312271822794922764425621228478150396422665986525042545859750798998113048770517902786734730067222496208596245689114025445993382407408144641662247204473877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735230551115153719248814038613095993718851987475733583305771012600758364234371451063726106770936364091491772780928158009829023908915453650197178009939607552 rfl
  have hInt115 : (3151312271822794922764425621228478150396422665986525042545859750798998113048770517902786734730067222496208596245689114025445993382407408144641662247204473877 : Int) * 1099511627776 < ((518209770022 : Int)+1) * 6686297106033975502365922583457476923051726401965151806344131328144452914572466311721492557194935868174870485715857803542437257082830848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951066554918821783117108544844380929332874414489418223038360315543694550338094860657766450423999504083378712934929645532608233173915394349802821990060392447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogK : Rat) * L2.lo))) = N3.frac (518209770022) 1099511627776 := root129_rdn_cert (518209770022 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((518209770026 : Int)-1) * 33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 < (15756561359201311125472450840943082008193122221963024055143649084407114851252554376373908374694368797179135931710321218402677101547147926603241207281294377879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24409206253990074317203237487779983130372428805409832474325095776286481873555453906599585979678190905112059199118899953798384199514458335415404937976536367103 rfl
  have hInt119 : (15756561359201311125472450840943082008193122221963024055143649084407114851252554376373908374694368797179135931710321218402677101547147926603241207281294377879 : Int) * 1099511627776 ≤ (518209770026 : Int) * 33431485530169877511829612917287384615258632009825759031720656640722264572862331558607462785974679340874352428579289017712186285414154240000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9022279276179803194626375429507401484886203204415926557395560864435782699306877652007876806296488435762293229460389063913802085899695904584595062023463632896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogUp - q11EdgeS004G032082P06LogDown) / q11EdgeS004G032082P06LogDown)) + ((q11EdgeS004G032082P06LogK : Rat) * L2.hi))) = N3.frac (518209770026) 1099511627776 := root129_rup_cert (518209770026 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082P06LogPositive.lo = N3.frac (259104885011) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G032082P06LogPositive.hi = N3.frac (259104885013) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (518209770022 : Int) * 549755813888 = (259104885011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogK : Rat) * L2.lo))) = q11EdgeS004G032082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (518209770026 : Int) * 549755813888 = (259104885013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082P06LogY * q11EdgeS004G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P06LogY) * q11EdgeS004G032082P06LogP6) / ((1 : Rat) - (q11EdgeS004G032082P06LogY ^ 2))))) + ((q11EdgeS004G032082P06LogUp - q11EdgeS004G032082P06LogDown) / q11EdgeS004G032082P06LogDown)) + ((q11EdgeS004G032082P06LogK : Rat) * L2.hi))) = q11EdgeS004G032082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082P06LogValue : QI := ⟨((259104885011 : Rat) / 549755813888), ((259104885013 : Rat) / 549755813888)⟩
theorem q11EdgeS004G032082P06LogValue_exact : logI q11EdgeS004G032082P06LogArgument = q11EdgeS004G032082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P06LogArgument q11EdgeS004G032082P06LogK q11EdgeS004G032082P06LogPositive q11EdgeS004G032082P06LogValue q11EdgeS004G032082P06LogK_exact q11EdgeS004G032082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P06LogArgument = N3.frac (262063957703352651573754520717262301985761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (262063957703352651573754520717262301985761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262063957703352651573754520717262301985760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P06LogPositive.lo = N3.frac (259104885011) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G032082P06LogPositive.hi = N3.frac (259104885013) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G032082P06LogValue.lo = N3.frac (259104885011) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G032082P06LogValue.hi = N3.frac (259104885013) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (259104885011 : Int) * 549755813888 = (259104885011 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G032082P06LogPositive.lo = q11EdgeS004G032082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259104885013 : Int) * 549755813888 = (259104885013 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G032082P06LogPositive.hi = q11EdgeS004G032082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P06AtanMagnitude : Rat := ((333744090584626099569 : Rat) / 388173723612500000000)
def q11EdgeS004G032082P06AtanReduced : Rat := ((333744090584626099569 : Rat) / 388173723612500000000)
def q11EdgeS004G032082P06AtanRatio : Rat := ((170455191501004398276 : Rat) / 2553927166203878298707)
def q11EdgeS004G032082P06AtanDown : Rat := ((73384028937 : Rat) / 1099511627776)
def q11EdgeS004G032082P06AtanUp : Rat := ((36692014469 : Rat) / 549755813888)
def q11EdgeS004G032082P06AtanIndex : Nat := 3
theorem q11EdgeS004G032082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P06AtanArgument = q11EdgeS004G032082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P06AtanArgument = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (333744090584626099569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333744090584626099569 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P06AtanMagnitude = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (333744090584626099569 : Int) * 388173723612500000000 = (333744090584626099569 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P06AtanArgument = q11EdgeS004G032082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P06AtanMagnitude = q11EdgeS004G032082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P06AtanMagnitude = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (333744090584626099569 : Int) * 1 ≤ (1 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54429633027873900431 rfl
  have hBridge6 : q11EdgeS004G032082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P06AtanReduced = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (333744090584626099569 : Int) * 388173723612500000000 = (333744090584626099569 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P06AtanMagnitude = q11EdgeS004G032082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P06AtanIndex_exact : atIdx q11EdgeS004G032082P06AtanReduced = q11EdgeS004G032082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P06AtanReduced = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt12 : (1 : Int) * 388173723612500000000 ≤ (333744090584626099569 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2281779001064508796552 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt24 : (3 : Int) * 388173723612500000000 ≤ (333744090584626099569 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505431553839508796552 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt36 : (5 : Int) * 388173723612500000000 ≤ (333744090584626099569 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729084106614508796552 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P06AtanIndex]
theorem q11EdgeS004G032082P06AtanRatio_exact : (q11EdgeS004G032082P06AtanReduced - (q11EdgeS004G032082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P06AtanReduced * ((q11EdgeS004G032082P06AtanIndex : Rat) / 4)) = q11EdgeS004G032082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P06AtanReduced = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((333744090584626099569 : Int) * 4 - (3 : Int) * 388173723612500000000) * (388173723612500000000 : Int) = (42613797875251099569 : Int) * 388173723612500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P06AtanReduced - ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (42613797875251099569) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333744090584626099569 : Int) * (3 : Int) * (1552694894450000000000 : Int) = (1001232271753878298707 : Int) * 388173723612500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P06AtanReduced * ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1001232271753878298707) (1552694894450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1552694894450000000000 + (1001232271753878298707 : Int) * 1) * (1552694894450000000000 : Int) = (2553927166203878298707 : Int) * 1 * 1552694894450000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P06AtanReduced * ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2553927166203878298707) (1552694894450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2553927166203878298707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2553927166203878298707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42613797875251099569 : Int) * 1552694894450000000000 * (2553927166203878298707 : Int) = (170455191501004398276 : Int) * 388173723612500000000 * (2553927166203878298707 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P06AtanReduced - ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P06AtanReduced * ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (170455191501004398276) (2553927166203878298707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P06AtanRatio = N3.frac (170455191501004398276) (2553927166203878298707) := rfl
  have hInt35 : (2553927166203878298707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2553927166203878298707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (170455191501004398276 : Int) * 2553927166203878298707 = (170455191501004398276 : Int) * 2553927166203878298707 := rfl
  have hBridge38 : ((q11EdgeS004G032082P06AtanReduced - ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P06AtanReduced * ((q11EdgeS004G032082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P06AtanDown_exact : rdn q11EdgeS004G032082P06AtanRatio = q11EdgeS004G032082P06AtanDown := by
  have hBridge1 : q11EdgeS004G032082P06AtanRatio = N3.frac (170455191501004398276) (2553927166203878298707) := rfl
  have hInt2 : 0 < (2553927166203878298707 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73384028937 : Int) * 2553927166203878298707 ≤ (170455191501004398276 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2443333173439350429717 rfl
  have hInt4 : (170455191501004398276 : Int) * 1099511627776 < ((73384028937 : Int)+1) * 2553927166203878298707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110593992764527868989 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P06AtanRatio) = N3.frac (73384028937) 1099511627776 := root129_rdn_cert (73384028937 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73384028937 : Int) * 1099511627776 = (73384028937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P06AtanRatio) = q11EdgeS004G032082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P06AtanUp_exact : rup q11EdgeS004G032082P06AtanRatio = q11EdgeS004G032082P06AtanUp := by
  have hBridge1 : q11EdgeS004G032082P06AtanRatio = N3.frac (170455191501004398276) (2553927166203878298707) := rfl
  have hInt2 : 0 < (2553927166203878298707 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73384028938 : Int)-1) * 2553927166203878298707 < (170455191501004398276 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2443333173439350429716 rfl
  have hInt4 : (170455191501004398276 : Int) * 1099511627776 ≤ (73384028938 : Int) * 2553927166203878298707 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110593992764527868990 rfl
  have hBridge5 : (rup q11EdgeS004G032082P06AtanRatio) = N3.frac (73384028938) 1099511627776 := root129_rup_cert (73384028938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P06AtanUp = N3.frac (36692014469) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73384028938 : Int) * 549755813888 = (36692014469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P06AtanRatio) = q11EdgeS004G032082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P06AtanH0 : Rat := ((992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G032082P06AtanH1 : Rat := ((820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G032082P06AtanH2 : Rat := ((135615840703624285562246396038039114844421024525354957790653268910621292557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G032082P06AtanH3 : Rat := ((16021021556067789220627760924691930199073284573031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G032082P06AtanH4 : Rat := ((13249717074433682841618215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P06AtanP1 : Rat := ((5385215703026453349969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082P06AtanP2 : Rat := ((29000548168122698200300726506138582392300961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082P06AtanP3 : Rat := ((156174207391349400028973503288390941372490280026027661572508020209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082P06AtanP4 : Rat := ((841031794051604786359911317101689649904402806118047258379219183683400389454648001523521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082P06AtanP5 : Rat := ((4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082P06AtanP6 : Rat := ((24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082P06AtanH6_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 6 0 = q11EdgeS004G032082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P06AtanH5_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 5 1 = q11EdgeS004G032082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5385215703026453349969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH6)) = q11EdgeS004G032082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P06AtanDown ^ 2) 5 0 q11EdgeS004G032082P06AtanH6 q11EdgeS004G032082P06AtanH5 q11EdgeS004G032082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8df081bde95ad704 : q11EdgeS004G032082P06AtanH4 = N3.frac (13249717074433682841618215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanH4_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 4 2 = q11EdgeS004G032082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH4 = N3.frac (13249717074433682841618215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8df081bde95ad704
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5385215703026453349969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5385215703026453349969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH5) = N3.frac (-5385215703026453349969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5385215703026453349969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249717074433682841618215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH5)) = N3.frac (13249717074433682841618215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249717074433682841618215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249717074433682841618215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH5)) = q11EdgeS004G032082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P06AtanDown ^ 2) 4 1 q11EdgeS004G032082P06AtanH5 q11EdgeS004G032082P06AtanH4 q11EdgeS004G032082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43e1949d46269dc7 : q11EdgeS004G032082P06AtanH3 = N3.frac (16021021556067789220627760924691930199073284573031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanH3_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 3 3 = q11EdgeS004G032082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH3 = N3.frac (16021021556067789220627760924691930199073284573031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43e1949d46269dc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P06AtanH4 = N3.frac (13249717074433682841618215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8df081bde95ad704
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5385215703026453349969 : Int) * (13249717074433682841618215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7928064938877554230396033598169002448853342815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH4) = N3.frac (-7928064938877554230396033598169002448853342815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7928064938877554230396033598169002448853342815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16021021556067789220627760924691930199073284573031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH4)) = N3.frac (16021021556067789220627760924691930199073284573031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16021021556067789220627760924691930199073284573031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16021021556067789220627760924691930199073284573031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH4)) = q11EdgeS004G032082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P06AtanDown ^ 2) 3 2 q11EdgeS004G032082P06AtanH4 q11EdgeS004G032082P06AtanH3 q11EdgeS004G032082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d5cefec95c62a35 : q11EdgeS004G032082P06AtanH2 = N3.frac (135615840703624285562246396038039114844421024525354957790653268910621292557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanH2_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 2 4 = q11EdgeS004G032082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH2 = N3.frac (135615840703624285562246396038039114844421024525354957790653268910621292557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d5cefec95c62a35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P06AtanH3 = N3.frac (16021021556067789220627760924691930199073284573031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43e1949d46269dc7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5385215703026453349969 : Int) * (16021021556067789220627760924691930199073284573031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-86276656862261563133502303833122174859047106813540396942081717782086039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH3) = N3.frac (-86276656862261563133502303833122174859047106813540396942081717782086039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-86276656862261563133502303833122174859047106813540396942081717782086039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135615840703624285562246396038039114844421024525354957790653268910621292557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH3)) = N3.frac (135615840703624285562246396038039114844421024525354957790653268910621292557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135615840703624285562246396038039114844421024525354957790653268910621292557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135615840703624285562246396038039114844421024525354957790653268910621292557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH3)) = q11EdgeS004G032082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P06AtanDown ^ 2) 2 3 q11EdgeS004G032082P06AtanH3 q11EdgeS004G032082P06AtanH2 q11EdgeS004G032082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_086a0b939b1fcd60 : q11EdgeS004G032082P06AtanH1 = N3.frac (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanH1_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 1 5 = q11EdgeS004G032082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH1 = N3.frac (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_086a0b939b1fcd60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P06AtanH2 = N3.frac (135615840703624285562246396038039114844421024525354957790653268910621292557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d5cefec95c62a35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5385215703026453349969 : Int) * (135615840703624285562246396038039114844421024525354957790653268910621292557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-730320554936291564917438604331870924436599726958780092692078917178144862123739955004233455880733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH2) = N3.frac (-730320554936291564917438604331870924436599726958780092692078917178144862123739955004233455880733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-730320554936291564917438604331870924436599726958780092692078917178144862123739955004233455880733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH2)) = N3.frac (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH2)) = q11EdgeS004G032082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P06AtanDown ^ 2) 1 4 q11EdgeS004G032082P06AtanH2 q11EdgeS004G032082P06AtanH1 q11EdgeS004G032082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9637d7dfbda3a3fc : q11EdgeS004G032082P06AtanH0 = N3.frac (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanH0_exact : hsum (-q11EdgeS004G032082P06AtanDown ^ 2) 0 6 = q11EdgeS004G032082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge8 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (-5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P06AtanH0 = N3.frac (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9637d7dfbda3a3fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P06AtanH1 = N3.frac (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_086a0b939b1fcd60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5385215703026453349969 : Int) * (820164047164741507027331041062281951348731441926434976151534782260020159839175391893827703102939561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1472253435283098226050369433930251008764636081392283476259049866984668370744699267014346960308170699759431956813262741203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH1) = N3.frac (-1472253435283098226050369433930251008764636081392283476259049866984668370744699267014346960308170699759431956813262741203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1472253435283098226050369433930251008764636081392283476259049866984668370744699267014346960308170699759431956813262741203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH1)) = N3.frac (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P06AtanDown ^ 2)) * q11EdgeS004G032082P06AtanH1)) = q11EdgeS004G032082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P06AtanDown ^ 2) 0 5 q11EdgeS004G032082P06AtanH1 q11EdgeS004G032082P06AtanH0 q11EdgeS004G032082P06AtanH1_exact hBridge33
theorem q11EdgeS004G032082P06AtanP0_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2542981d5df453ea : q11EdgeS004G032082P06AtanP1 = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanP1_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP1 = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2542981d5df453ea
  have hBridge2 : q11EdgeS004G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge10 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5385215703026453349969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06AtanP0 * (q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5385215703026453349969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5385215703026453349969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P06AtanP0 * (q11EdgeS004G032082P06AtanDown ^ 2)) = q11EdgeS004G032082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06AtanDown ^ 2) 0 q11EdgeS004G032082P06AtanP0 q11EdgeS004G032082P06AtanP1 q11EdgeS004G032082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f14e9cf7bce3d997 : q11EdgeS004G032082P06AtanP2 = N3.frac (29000548168122698200300726506138582392300961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanP2_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP2 = N3.frac (29000548168122698200300726506138582392300961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f14e9cf7bce3d997
  have hBridge2 : q11EdgeS004G032082P06AtanP1 = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2542981d5df453ea
  have hBridge3 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge10 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5385215703026453349969 : Int) * (5385215703026453349969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29000548168122698200300726506138582392300961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06AtanP1 * (q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (29000548168122698200300726506138582392300961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29000548168122698200300726506138582392300961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29000548168122698200300726506138582392300961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P06AtanP1 * (q11EdgeS004G032082P06AtanDown ^ 2)) = q11EdgeS004G032082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06AtanDown ^ 2) 1 q11EdgeS004G032082P06AtanP1 q11EdgeS004G032082P06AtanP2 q11EdgeS004G032082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2258c5723f915727 : q11EdgeS004G032082P06AtanP3 = N3.frac (156174207391349400028973503288390941372490280026027661572508020209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanP3_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP3 = N3.frac (156174207391349400028973503288390941372490280026027661572508020209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2258c5723f915727
  have hBridge2 : q11EdgeS004G032082P06AtanP2 = N3.frac (29000548168122698200300726506138582392300961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f14e9cf7bce3d997
  have hBridge3 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge10 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29000548168122698200300726506138582392300961 : Int) * (5385215703026453349969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (156174207391349400028973503288390941372490280026027661572508020209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06AtanP2 * (q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (156174207391349400028973503288390941372490280026027661572508020209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156174207391349400028973503288390941372490280026027661572508020209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (156174207391349400028973503288390941372490280026027661572508020209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P06AtanP2 * (q11EdgeS004G032082P06AtanDown ^ 2)) = q11EdgeS004G032082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06AtanDown ^ 2) 2 q11EdgeS004G032082P06AtanP2 q11EdgeS004G032082P06AtanP3 q11EdgeS004G032082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afe3ca5b24c8923b : q11EdgeS004G032082P06AtanP4 = N3.frac (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanP4_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP4 = N3.frac (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afe3ca5b24c8923b
  have hBridge2 : q11EdgeS004G032082P06AtanP3 = N3.frac (156174207391349400028973503288390941372490280026027661572508020209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2258c5723f915727
  have hBridge3 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge10 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156174207391349400028973503288390941372490280026027661572508020209 : Int) * (5385215703026453349969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06AtanP3 * (q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P06AtanP3 * (q11EdgeS004G032082P06AtanDown ^ 2)) = q11EdgeS004G032082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06AtanDown ^ 2) 3 q11EdgeS004G032082P06AtanP3 q11EdgeS004G032082P06AtanP4 q11EdgeS004G032082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d535460b1462cd3 : q11EdgeS004G032082P06AtanP5 = N3.frac (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanP5_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP5 = N3.frac (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d535460b1462cd3
  have hBridge2 : q11EdgeS004G032082P06AtanP4 = N3.frac (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afe3ca5b24c8923b
  have hBridge3 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge10 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (841031794051604786359911317101689649904402806118047258379219183683400389454648001523521 : Int) * (5385215703026453349969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06AtanP4 * (q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P06AtanP4 * (q11EdgeS004G032082P06AtanDown ^ 2)) = q11EdgeS004G032082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06AtanDown ^ 2) 4 q11EdgeS004G032082P06AtanP4 q11EdgeS004G032082P06AtanP5 q11EdgeS004G032082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3cc64b54647df37 : q11EdgeS004G032082P06AtanP6 = N3.frac (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanP6_exact : (q11EdgeS004G032082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P06AtanP6 = N3.frac (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a3cc64b54647df37
  have hBridge2 : q11EdgeS004G032082P06AtanP5 = N3.frac (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d535460b1462cd3
  have hBridge3 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73384028937 : Int) * (73384028937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5385215703026453349969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P06AtanDown ^ 2) = (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanDown) := pow_two q11EdgeS004G032082P06AtanDown
  have hBridge10 : (q11EdgeS004G032082P06AtanDown ^ 2) = N3.frac (5385215703026453349969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4529137624071212196238457668403085762160857171414318822344055835303475610510421509140227913688271146198120849 : Int) * (5385215703026453349969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P06AtanP5 * (q11EdgeS004G032082P06AtanDown ^ 2)) = N3.frac (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P06AtanP5 * (q11EdgeS004G032082P06AtanDown ^ 2)) = q11EdgeS004G032082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P06AtanDown ^ 2) 5 q11EdgeS004G032082P06AtanP5 q11EdgeS004G032082P06AtanP6 q11EdgeS004G032082P06AtanP5_exact hBridge19
def q11EdgeS004G032082P06AtanSeries : QI := ⟨((1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447 : Rat) / (5005 * 2 ^ 520)), ((1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G032082P06AtanShifted : QI := ⟨((1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G032082P06AtanPositive : QI := ⟨((1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G032082P06AtanValue : QI := ⟨((780812306671 : Rat) / 1099511627776), ((780812306673 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2619626daabe8bd1 : q11EdgeS004G032082P06AtanSeries.lo = N3.frac (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_105935f9d8ac23a2 : q11EdgeS004G032082P06AtanSeries.hi = N3.frac (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanSeries_exact : atser q11EdgeS004G032082P06AtanRatio = q11EdgeS004G032082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P06AtanRatio q11EdgeS004G032082P06AtanDown q11EdgeS004G032082P06AtanUp q11EdgeS004G032082P06AtanH0 q11EdgeS004G032082P06AtanP6 q11EdgeS004G032082P06AtanSeries
    q11EdgeS004G032082P06AtanDown_exact q11EdgeS004G032082P06AtanUp_exact q11EdgeS004G032082P06AtanH0_exact q11EdgeS004G032082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P06AtanDown = N3.frac (73384028937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P06AtanUp = N3.frac (36692014469) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082P06AtanH0 = N3.frac (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9637d7dfbda3a3fc
  have hBridge7 : q11EdgeS004G032082P06AtanP6 = N3.frac (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a3cc64b54647df37
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73384028937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73384028937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (73384028937 : Int) * (992693949628176708791478511787229320608172094157858768963544802401164666105739160665399114052544894403063289252694522208557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (72847881525098939988503281408007732050564951396356196547579969277503014940005505668043740760286117869366005759962135922974136037013909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanH0) = N3.frac (72847881525098939988503281408007732050564951396356196547579969277503014940005505668043740760286117869366005759962135922974136037013909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73384028937 : Int) * (24390383054316213572055780703190221406123429832466514693564123151490269874136393221817801504695998004725147707327435501628752403681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) = N3.frac (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) / (13 : Rat)) = N3.frac (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((72847881525098939988503281408007732050564951396356196547579969277503014940005505668043740760286117869366005759962135922974136037013909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanH0) - ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) / (13 : Rat))) = N3.frac (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((72847881525098939988503281408007732050564951396356196547579969277503014940005505668043740760286117869366005759962135922974136037013909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1789864575842455459520013545701037415882398603819411776356045301013993599117564428074688205362333258966844502086115733785525477022934809317097 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1144879903438955988070336055514682718477908631169994822056787639766157616723632517957509402378368136259175089274938364524602390014379860699486562298223089708137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanH0) + ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) / (13 : Rat))) = N3.frac (1144879903438955988070336055514682718477908631169994822056787639766157616723632517957509402378368136259175089274938364524602390014379860699486562298223089708137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36692014469 : Int) * 1099511627776 - (73384028937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G032082P06AtanUp - q11EdgeS004G032082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1144879903438955988070336055514682718477908631169994822056787639766157616723632517957509402378368136259175089274938364524602390014379860699486562298223089708137 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanH0) + ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P06AtanUp - q11EdgeS004G032082P06AtanDown)) = N3.frac (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082P06AtanSeries.lo = N3.frac (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2619626daabe8bd1
  have hBridge52 : q11EdgeS004G032082P06AtanSeries.hi = N3.frac (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_105935f9d8ac23a2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanH0) - ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) / (13 : Rat))) = q11EdgeS004G032082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanH0) + ((q11EdgeS004G032082P06AtanDown * q11EdgeS004G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P06AtanUp - q11EdgeS004G032082P06AtanDown)) = q11EdgeS004G032082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_97c4bbb3b610843f : q11EdgeS004G032082P06AtanShifted.lo = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ead8e210d6b73c3 : q11EdgeS004G032082P06AtanShifted.hi = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanShifted_exact : atanS q11EdgeS004G032082P06AtanReduced = q11EdgeS004G032082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P06AtanReduced q11EdgeS004G032082P06AtanRatio q11EdgeS004G032082P06AtanIndex q11EdgeS004G032082P06AtanSeries q11EdgeS004G032082P06AtanShifted
    q11EdgeS004G032082P06AtanIndex_exact q11EdgeS004G032082P06AtanRatio_exact q11EdgeS004G032082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P06AtanSeries.lo = N3.frac (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2619626daabe8bd1
  have hBridge9 : q11EdgeS004G032082P06AtanSeries.hi = N3.frac (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_105935f9d8ac23a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1144879903438954609874612656823978888067478441371184592609862698819089822568750737182438081853758518749256960278328960054335783705264845844869254638419915543447 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P06AtanSeries.lo) = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1144879903454580339564667596632747612613023428530266555760825820376207697306557503510302329307070268305007866590593298314865030161971577817761400166181072039017 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P06AtanSeries.hi) = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P06AtanShifted.lo = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97c4bbb3b610843f
  have hBridge21 : q11EdgeS004G032082P06AtanShifted.hi = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ead8e210d6b73c3
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P06AtanSeries.lo) = q11EdgeS004G032082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P06AtanSeries.hi) = q11EdgeS004G032082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_42ce1690c8b403d2 : q11EdgeS004G032082P06AtanPositive.lo = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93bc483c242343d0 : q11EdgeS004G032082P06AtanPositive.hi = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P06AtanPositive_exact : atanP q11EdgeS004G032082P06AtanMagnitude = q11EdgeS004G032082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P06AtanMagnitude q11EdgeS004G032082P06AtanReduced q11EdgeS004G032082P06AtanShifted q11EdgeS004G032082P06AtanPositive
    q11EdgeS004G032082P06AtanReduced_exact q11EdgeS004G032082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P06AtanMagnitude = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hInt5 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (333744090584626099569 : Int) * 1 ≤ (1 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54429633027873900431 rfl
  have hBridge8 : q11EdgeS004G032082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P06AtanShifted.lo = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97c4bbb3b610843f
  have hBridge10 : q11EdgeS004G032082P06AtanShifted.hi = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ead8e210d6b73c3
  have hBridge11 : q11EdgeS004G032082P06AtanPositive.lo = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42ce1690c8b403d2
  have hBridge12 : q11EdgeS004G032082P06AtanPositive.hi = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93bc483c242343d0
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G032082P06AtanShifted.lo = q11EdgeS004G032082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G032082P06AtanShifted.hi = q11EdgeS004G032082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G032082P06AtanValue_exact : atanI q11EdgeS004G032082P06AtanArgument = q11EdgeS004G032082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P06AtanArgument q11EdgeS004G032082P06AtanMagnitude q11EdgeS004G032082P06AtanPositive q11EdgeS004G032082P06AtanValue
    q11EdgeS004G032082P06AtanMagnitude_exact q11EdgeS004G032082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P06AtanArgument = N3.frac (333744090584626099569) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (333744090584626099569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333744090584626099569 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P06AtanPositive.lo = N3.frac (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42ce1690c8b403d2
  have hBridge10 : q11EdgeS004G032082P06AtanPositive.hi = N3.frac (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93bc483c242343d0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (780812306671 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1601818727758575791486433291993903169203776875755143373042761218589316142594020719000645469791248043072011783787478334432051956721844530346583209125681825350197710005706162176 rfl
  have hInt13 : (1163452714018132451575141069974777556356587122237171011255094886945583955481288572753519390827220444284951126621285468244262238447673108914897325725843681006814307214290418151 : Int) * 1099511627776 < ((780812306671 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36513271493443214455168151268310206480652468289410554093626111142798822506518895718431211417866987582007001618365481108061280179371108876607718932800862649802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P06AtanPositive.lo) = N3.frac (780812306671) 1099511627776 := root129_rdn_cert (780812306671 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((780812306673 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1601963243855826725371875091315967457528967527300446787062104570857790489667918985342814642074983136862879973171734364768372304748696919743780442012558978828616121613302104063 rfl
  have hInt17 : (1163452714019622637284830600915142925710576455762712617173710217011857310633878028466264682467479651421695398072569841364032281866172474990425474691939648051330962802993432089 : Int) * 1099511627776 ≤ (780812306673 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36368755396192280569726351946245918155461816744107140074282758874324475432620629376262039134131893791138812234109450771740932152518719479410486045923709171383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS004G032082P06AtanPositive.hi) = N3.frac (780812306673) 1099511627776 := root129_rup_cert (780812306673 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P06AtanValue.lo = N3.frac (780812306671) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082P06AtanValue.hi = N3.frac (780812306673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780812306671 : Int) * 1099511627776 = (780812306671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P06AtanPositive.lo) = q11EdgeS004G032082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (780812306673 : Int) * 1099511627776 = (780812306673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P06AtanPositive.hi) = q11EdgeS004G032082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P06 : EV := ⟨⟨((6987970859 : Rat) / 137438953472), ((55903766877 : Rat) / 1099511627776)⟩, ⟨((259104885011 : Rat) / 1099511627776), ((259104885013 : Rat) / 1099511627776)⟩, ⟨((780812306671 : Rat) / 1099511627776), ((780812306673 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082P06AtU_exact : edge q11EdgeS004G032082P06U q11EdgeS004G032082Y = q11EdgeS004G032082P06 := by
  refine q11Edge082_exact q11EdgeS004G032082P06U q11EdgeS004G032082Y q11EdgeS004G032082P06LogArgument q11EdgeS004G032082P06AtanArgument q11EdgeS004G032082P06LogValue q11EdgeS004G032082P06AtanValue q11EdgeS004G032082P06
    q11EdgeS004G032082P06LogArgument_exact q11EdgeS004G032082P06AtanArgument_exact q11EdgeS004G032082P06LogValue_exact q11EdgeS004G032082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P06U = N3.frac (333744090584626099569) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (333744090584626099569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333744090584626099569 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P06LogValue.lo = N3.frac (259104885011) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G032082P06LogValue.hi = N3.frac (259104885013) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (259104885011 : Int) * (1099511627776 : Int) = (259104885011 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) = N3.frac (259104885011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (259104885013 : Int) * (1099511627776 : Int) = (259104885013 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) = N3.frac (259104885013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P06AtanValue.lo = N3.frac (780812306671) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082P06AtanValue.hi = N3.frac (780812306673) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((259104885011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-840406742765 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) - (1 : Rat)) = N3.frac (-840406742765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88938543351932700709886099456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (333744090584626099569 : Int) * (-840406742765 : Int) * (88938543351932700709886099456000 : Int) = (-56096156817058544984837972073657 : Int) * 404445669809923405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) - (1 : Rat))) = N3.frac (-56096156817058544984837972073657) (88938543351932700709886099456000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (780812306671 : Int) * (2779329479747896897183940608 : Int) = (1894317628268420899806171875 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.lo) = N3.frac (1894317628268420899806171875) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88938543351932700709886099456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88938543351932700709886099456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-56096156817058544984837972073657 : Int) * 2779329479747896897183940608 + (1894317628268420899806171875 : Int) * 88938543351932700709886099456000) * (88938543351932700709886099456000 : Int) = (4522007287530923808959527926343 : Int) * 88938543351932700709886099456000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.lo)) = N3.frac (4522007287530923808959527926343) (88938543351932700709886099456000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((259104885013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-840406742763 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) - (1 : Rat)) = N3.frac (-840406742763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (333744090584626099569 : Int) * (-840406742763 : Int) * (444692716759663503549430497280000 : Int) = (-280480784084625236743020608169147 : Int) * 404445669809923405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) - (1 : Rat))) = N3.frac (-280480784084625236743020608169147) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (780812306673 : Int) * (2779329479747896897183940608 : Int) = (1894317628273273071351328125 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.hi) = N3.frac (1894317628273273071351328125) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-280480784084625236743020608169147 : Int) * 2779329479747896897183940608 + (1894317628273273071351328125 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (22610036439098454673191891830853 : Int) * 444692716759663503549430497280000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.hi)) = N3.frac (22610036439098454673191891830853) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88938543351932700709886099456000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (55903766872 : Int) * 88938543351932700709886099456000 ≤ (4522007287530923808959527926343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46349354007303193536291739271168 rfl
  have hInt80 : (4522007287530923808959527926343 : Int) * 1099511627776 < ((55903766872 : Int)+1) * 88938543351932700709886099456000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42589189344629507173594360184831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.lo))) = N3.frac (55903766872) 1099511627776 := root129_rdn_cert (55903766872 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((55903766877 : Int)-1) * 444692716759663503549430497280000 < (22610036439098454673191891830853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40489965014610034040226791292927 rfl
  have hInt84 : (22610036439098454673191891830853 : Int) * 1099511627776 ≤ (55903766877 : Int) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404202751745053469509203705987072 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.hi))) = N3.frac (55903766877) 1099511627776 := root129_rup_cert (55903766877 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P06.g.lo = N3.frac (6987970859) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (55903766872 : Int) * 137438953472 = (6987970859 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.lo))) = q11EdgeS004G032082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P06.g.hi = N3.frac (55903766877) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (55903766877 : Int) * 1099511627776 = (55903766877 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P06AtanValue.hi))) = q11EdgeS004G032082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P06.l.lo = N3.frac (259104885011) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (259104885011 : Int) * 1099511627776 = (259104885011 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.lo) = q11EdgeS004G032082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P06.l.hi = N3.frac (259104885013) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (259104885013 : Int) * 1099511627776 = (259104885013 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P06LogValue.hi) = q11EdgeS004G032082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P06.a.lo = N3.frac (780812306671) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (780812306671 : Int) * 1099511627776 = (780812306671 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082P06AtanValue.lo = q11EdgeS004G032082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P06.a.hi = N3.frac (780812306673) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (780812306673 : Int) * 1099511627776 = (780812306673 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082P06AtanValue.hi = q11EdgeS004G032082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P06_exact : edge (q11EdgeS004G032082X - pinnedEdge 6) q11EdgeS004G032082Y = q11EdgeS004G032082P06 := by
  rw [q11EdgeS004G032082P06U_exact]
  exact q11EdgeS004G032082P06AtU_exact

end Li2Lean.P0.Q11Data
end
