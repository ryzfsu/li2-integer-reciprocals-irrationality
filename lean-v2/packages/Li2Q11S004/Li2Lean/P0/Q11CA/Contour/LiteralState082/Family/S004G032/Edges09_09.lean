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
def q11EdgeS004G032082F00U : Rat := ((940412595299511207069 : Rat) / 404445669809923405000)
def q11EdgeS004G032082F00LogArgument : Rat := ((1035054689101155788082544481269929395570761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082F00AtanArgument : Rat := ((134344656471358743867 : Rat) / 55453389087500000000)
theorem q11EdgeS004G032082F00U_exact : q11EdgeS004G032082X + frequencyEdge 0 = q11EdgeS004G032082F00U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 2 + (1 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (940412595299511207069 : Int) * 404445669809923405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G032082X + frequencyEdge 0) = N3.frac (940412595299511207069) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082F00U = N3.frac (940412595299511207069) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (940412595299511207069 : Int) * 404445669809923405000 = (940412595299511207069 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X + frequencyEdge 0) = q11EdgeS004G032082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082F00LogArgument_exact : q11EdgeS004G032082F00U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082F00LogArgument := by
  have hBridge1 : q11EdgeS004G032082F00U = N3.frac (940412595299511207069) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (940412595299511207069 : Int) * (940412595299511207069 : Int) * (163576299827997588403941811966794025000000 : Int) = (884375849397962248032388231269929395570761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082F00U * q11EdgeS004G032082F00U) = N3.frac (884375849397962248032388231269929395570761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00U ^ 2) = (q11EdgeS004G032082F00U * q11EdgeS004G032082F00U) := pow_two q11EdgeS004G032082F00U
  have hBridge8 : (q11EdgeS004G032082F00U ^ 2) = N3.frac (884375849397962248032388231269929395570761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((884375849397962248032388231269929395570761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (1035054689101155788082544481269929395570761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082F00U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (1035054689101155788082544481269929395570761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082F00LogArgument = N3.frac (1035054689101155788082544481269929395570761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1035054689101155788082544481269929395570761 : Int) * 163576299827997588403941811966794025000000 = (1035054689101155788082544481269929395570761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082F00U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082F00AtanArgument_exact : q11EdgeS004G032082F00U / q11EdgeS004G032082Y = q11EdgeS004G032082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G032082F00U = N3.frac (940412595299511207069) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (940412595299511207069 : Int) * 80889133961984681 * (55453389087500000000 : Int) = (134344656471358743867 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082F00U / q11EdgeS004G032082Y) = N3.frac (134344656471358743867) (55453389087500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082F00AtanArgument = N3.frac (134344656471358743867) (55453389087500000000) := rfl
  have hInt10 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (134344656471358743867 : Int) * 55453389087500000000 = (134344656471358743867 : Int) * 55453389087500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082F00U / q11EdgeS004G032082Y) = q11EdgeS004G032082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082F00LogK : Int := 3
def q11EdgeS004G032082F00LogDown : Rat := ((434833265595 : Rat) / 549755813888)
def q11EdgeS004G032082F00LogUp : Rat := ((869666531191 : Rat) / 1099511627776)
def q11EdgeS004G032082F00LogY : Rat := ((-114922548293 : Rat) / 984589079483)
theorem q11EdgeS004G032082F00LogK_exact : logRed q11EdgeS004G032082F00LogArgument = q11EdgeS004G032082F00LogK := by
  have hBridge1 : q11EdgeS004G032082F00LogArgument = N3.frac (1035054689101155788082544481269929395570761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37476099325998107169021763181888516590841 : Int) * 1035054689101155788082544481269929395570761 + (-237135895465192394546186670868326656401324 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082F00LogArgument.num = (1035054689101155788082544481269929395570761 : Int) ∧ q11EdgeS004G032082F00LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (37476099325998107169021763181888516590841) (-237135895465192394546186670868326656401324) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1035054689101155788082544481269929395570761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1035054689101155788082544481269929395570761 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1035054689101155788082544481269929395570761 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1308610398623980707231534495734352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1035054689101155788082544481269929395570761 : Int) * 1 * (1308610398623980707231534495734352200000000 : Int) = (1035054689101155788082544481269929395570761 : Int) * 163576299827997588403941811966794025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082F00LogArgument / pow2z (3 : Int)) = N3.frac (1035054689101155788082544481269929395570761) (1308610398623980707231534495734352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1308610398623980707231534495734352200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308610398623980707231534495734352199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1035054689101155788082544481269929395570761 : Int) * 3 ≤ (4 : Int) * 1308610398623980707231534495734352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129277527192455464678504539127620613287717 rfl
  have hBridge42 : (q11EdgeS004G032082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1308610398623980707231534495734352200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308610398623980707231534495734352199999999 rfl
  have hInt45 : (2 : Int) * 1308610398623980707231534495734352200000000 ≤ (1035054689101155788082544481269929395570761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487943270055505949784564452341083786712283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G032082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1035054689101155788082544481269929395570761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G032082F00LogDown_exact : rdn (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK) = q11EdgeS004G032082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogArgument = N3.frac (1035054689101155788082544481269929395570761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1308610398623980707231534495734352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1035054689101155788082544481269929395570761 : Int) * 1 * (1308610398623980707231534495734352200000000 : Int) = (1035054689101155788082544481269929395570761 : Int) * 163576299827997588403941811966794025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK) = N3.frac (1035054689101155788082544481269929395570761) (1308610398623980707231534495734352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1308610398623980707231534495734352200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869666531190 : Int) * 1308610398623980707231534495734352200000000 ≤ (1035054689101155788082544481269929395570761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312956070071031366905683868854113701057536 rfl
  have hInt18 : (1035054689101155788082544481269929395570761 : Int) * 1099511627776 < ((869666531190 : Int)+1) * 1308610398623980707231534495734352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995654328552949340325850626880238498942463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK)) = N3.frac (869666531190) 1099511627776 := root129_rdn_cert (869666531190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F00LogDown = N3.frac (434833265595) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869666531190 : Int) * 549755813888 = (434833265595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK)) = q11EdgeS004G032082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F00LogUp_exact : rup (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK) = q11EdgeS004G032082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogArgument = N3.frac (1035054689101155788082544481269929395570761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1308610398623980707231534495734352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1035054689101155788082544481269929395570761 : Int) * 1 * (1308610398623980707231534495734352200000000 : Int) = (1035054689101155788082544481269929395570761 : Int) * 163576299827997588403941811966794025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK) = N3.frac (1035054689101155788082544481269929395570761) (1308610398623980707231534495734352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1308610398623980707231534495734352200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869666531191 : Int)-1) * 1308610398623980707231534495734352200000000 < (1035054689101155788082544481269929395570761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312956070071031366905683868854113701057535 rfl
  have hInt18 : (1035054689101155788082544481269929395570761 : Int) * 1099511627776 ≤ (869666531191 : Int) * 1308610398623980707231534495734352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 995654328552949340325850626880238498942464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK)) = N3.frac (869666531191) 1099511627776 := root129_rup_cert (869666531191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F00LogUp = N3.frac (869666531191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869666531191 : Int) * 1099511627776 = (869666531191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082F00LogArgument / pow2z q11EdgeS004G032082F00LogK)) = q11EdgeS004G032082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F00LogY_exact : logCoordinate q11EdgeS004G032082F00LogDown = q11EdgeS004G032082F00LogY := by
  have hBridge1 : q11EdgeS004G032082F00LogDown = N3.frac (434833265595) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434833265595 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114922548293 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082F00LogDown - (1 : Rat)) = N3.frac (-114922548293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434833265595 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984589079483 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082F00LogDown + (1 : Rat)) = N3.frac (984589079483) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114922548293 : Int) * 549755813888 * (984589079483 : Int) = (-114922548293 : Int) * 549755813888 * (984589079483 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082F00LogDown - (1 : Rat)) / (q11EdgeS004G032082F00LogDown + (1 : Rat))) = N3.frac (-114922548293) (984589079483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082F00LogDown = ((q11EdgeS004G032082F00LogDown - (1 : Rat)) / (q11EdgeS004G032082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082F00LogDown = N3.frac (-114922548293) (984589079483) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt23 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114922548293 : Int) * 984589079483 = (-114922548293 : Int) * 984589079483 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082F00LogDown = q11EdgeS004G032082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082F00LogH0 : Rat := ((425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236 : Rat) / 423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255)
def q11EdgeS004G032082F00LogH1 : Rat := ((146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669 : Rat) / 437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295)
def q11EdgeS004G032082F00LogH2 : Rat := ((91078518790261208587379477033235064157645773978766914962286270329231745696 : Rat) / 450957159203480489685286726566471269730079299106482529179206716513458791655)
def q11EdgeS004G032082F00LogH3 : Rat := ((94033744599822768508202069581044491049135246387839 : Rat) / 651258332113642962362750070164799173176728211918053)
def q11EdgeS004G032082F00LogH4 : Rat := ((10782436938764406461944820 : Rat) / 95972149888280947863181611)
def q11EdgeS004G032082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F00LogP1 : Rat := ((13207192106156917213849 : Rat) / 969415655437181291547289)
def q11EdgeS004G032082F00LogP2 : Rat := ((174429923328933586812108676363990132797394801 : Rat) / 939766713006699801389249740497545704439723249521)
def q11EdgeS004G032082F00LogP3 : Rat := ((2303729506467447966723818361299513527895280884563735614578597799049 : Rat) / 911024564047435332697548942558527817636523836578752584200417609118098569)
def q11EdgeS004G032082F00LogP4 : Rat := ((30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601 : Rat) / 883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441)
def q11EdgeS004G032082F00LogP5 : Rat := ((401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249 : Rat) / 856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449)
def q11EdgeS004G032082F00LogP6 : Rat := ((5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401 : Rat) / 829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761)
theorem q11EdgeS004G032082F00LogH6_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 6 0 = q11EdgeS004G032082F00LogH6 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082F00LogH5_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 5 1 = q11EdgeS004G032082F00LogH5 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13207192106156917213849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 969415655437181291547289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH6)) = q11EdgeS004G032082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 5 0 q11EdgeS004G032082F00LogH6 q11EdgeS004G032082F00LogH5 q11EdgeS004G032082F00LogH6_exact hBridge32
theorem q11EdgeS004G032082F00LogH4_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 4 2 = q11EdgeS004G032082F00LogH4 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH4 = N3.frac (10782436938764406461944820) (95972149888280947863181611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10663572209808994207020179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13207192106156917213849 : Int) * (1 : Int) * (10663572209808994207020179 : Int) = (13207192106156917213849 : Int) * 969415655437181291547289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH5) = N3.frac (13207192106156917213849) (10663572209808994207020179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10663572209808994207020179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95972149888280947863181611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10663572209808994207020179 + (13207192106156917213849 : Int) * 9) * (95972149888280947863181611 : Int) = (10782436938764406461944820 : Int) * 9 * 10663572209808994207020179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH5)) = N3.frac (10782436938764406461944820) (95972149888280947863181611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95972149888280947863181611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95972149888280947863181611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10782436938764406461944820 : Int) * 95972149888280947863181611 = (10782436938764406461944820 : Int) * 95972149888280947863181611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH5)) = q11EdgeS004G032082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 4 1 q11EdgeS004G032082F00LogH5 q11EdgeS004G032082F00LogH4 q11EdgeS004G032082F00LogH5_exact hBridge32
theorem q11EdgeS004G032082F00LogH3_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 3 3 = q11EdgeS004G032082F00LogH3 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH3 = N3.frac (94033744599822768508202069581044491049135246387839) (651258332113642962362750070164799173176728211918053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F00LogH4 = N3.frac (10782436938764406461944820) (95972149888280947863181611) := rfl
  have hInt19 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95972149888280947863181611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93036904587663280337535724309257024739532601702579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13207192106156917213849 : Int) * (10782436938764406461944820 : Int) * (93036904587663280337535724309257024739532601702579 : Int) = (142405716022784024380906467398209472800377812180 : Int) * 969415655437181291547289 * 95972149888280947863181611 := rfl
  have hBridge23 : ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH4) = N3.frac (142405716022784024380906467398209472800377812180) (93036904587663280337535724309257024739532601702579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93036904587663280337535724309257024739532601702579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651258332113642962362750070164799173176728211918053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93036904587663280337535724309257024739532601702579 + (142405716022784024380906467398209472800377812180 : Int) * 7) * (651258332113642962362750070164799173176728211918053 : Int) = (94033744599822768508202069581044491049135246387839 : Int) * 7 * 93036904587663280337535724309257024739532601702579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH4)) = N3.frac (94033744599822768508202069581044491049135246387839) (651258332113642962362750070164799173176728211918053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651258332113642962362750070164799173176728211918053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651258332113642962362750070164799173176728211918053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94033744599822768508202069581044491049135246387839 : Int) * 651258332113642962362750070164799173176728211918053 = (94033744599822768508202069581044491049135246387839 : Int) * 651258332113642962362750070164799173176728211918053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH4)) = q11EdgeS004G032082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 3 2 q11EdgeS004G032082F00LogH4 q11EdgeS004G032082F00LogH3 q11EdgeS004G032082F00LogH4_exact hBridge32
theorem q11EdgeS004G032082F00LogH2_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 2 4 = q11EdgeS004G032082F00LogH2 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH2 = N3.frac (91078518790261208587379477033235064157645773978766914962286270329231745696) (450957159203480489685286726566471269730079299106482529179206716513458791655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F00LogH3 = N3.frac (94033744599822768508202069581044491049135246387839) (651258332113642962362750070164799173176728211918053) := rfl
  have hInt19 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (651258332113642962362750070164799173176728211918053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90191431840696097937057345313294253946015859821296505835841343302691758331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13207192106156917213849 : Int) * (94033744599822768508202069581044491049135246387839 : Int) * (90191431840696097937057345313294253946015859821296505835841343302691758331 : Int) = (177417389913022130064426343988162042325982831494081825288985405307997473 : Int) * 969415655437181291547289 * 651258332113642962362750070164799173176728211918053 := rfl
  have hBridge23 : ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH3) = N3.frac (177417389913022130064426343988162042325982831494081825288985405307997473) (90191431840696097937057345313294253946015859821296505835841343302691758331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90191431840696097937057345313294253946015859821296505835841343302691758331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (450957159203480489685286726566471269730079299106482529179206716513458791655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90191431840696097937057345313294253946015859821296505835841343302691758331 + (177417389913022130064426343988162042325982831494081825288985405307997473 : Int) * 5) * (450957159203480489685286726566471269730079299106482529179206716513458791655 : Int) = (91078518790261208587379477033235064157645773978766914962286270329231745696 : Int) * 5 * 90191431840696097937057345313294253946015859821296505835841343302691758331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH3)) = N3.frac (91078518790261208587379477033235064157645773978766914962286270329231745696) (450957159203480489685286726566471269730079299106482529179206716513458791655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (450957159203480489685286726566471269730079299106482529179206716513458791655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (450957159203480489685286726566471269730079299106482529179206716513458791655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91078518790261208587379477033235064157645773978766914962286270329231745696 : Int) * 450957159203480489685286726566471269730079299106482529179206716513458791655 = (91078518790261208587379477033235064157645773978766914962286270329231745696 : Int) * 450957159203480489685286726566471269730079299106482529179206716513458791655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH3)) = q11EdgeS004G032082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 2 3 q11EdgeS004G032082F00LogH3 q11EdgeS004G032082F00LogH2 q11EdgeS004G032082F00LogH3_exact hBridge32
theorem q11EdgeS004G032082F00LogH1_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 1 5 = q11EdgeS004G032082F00LogH1 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH1 = N3.frac (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669) (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F00LogH2 = N3.frac (91078518790261208587379477033235064157645773978766914962286270329231745696) (450957159203480489685286726566471269730079299106482529179206716513458791655) := rfl
  have hInt19 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (450957159203480489685286726566471269730079299106482529179206716513458791655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13207192106156917213849 : Int) * (91078518790261208587379477033235064157645773978766914962286270329231745696 : Int) * (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) = (1202891494407202291143319223146225459585400736279341147867697804784874605252019357251258817343904 : Int) * 969415655437181291547289 * 450957159203480489685286726566471269730079299106482529179206716513458791655 := rfl
  have hBridge23 : ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH2) = N3.frac (1202891494407202291143319223146225459585400736279341147867697804784874605252019357251258817343904) (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 + (1202891494407202291143319223146225459585400736279341147867697804784874605252019357251258817343904 : Int) * 3) * (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) = (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669 : Int) * 3 * 437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH2)) = N3.frac (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669) (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669 : Int) * 437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 = (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669 : Int) * 437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH2)) = q11EdgeS004G032082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 1 4 q11EdgeS004G032082F00LogH2 q11EdgeS004G032082F00LogH1 q11EdgeS004G032082F00LogH2_exact hBridge32
theorem q11EdgeS004G032082F00LogH0_exact : hsum (q11EdgeS004G032082F00LogY ^ 2) 0 6 = q11EdgeS004G032082F00LogH0 := by
  have hBridge1 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt2 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge6 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge8 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F00LogH0 = N3.frac (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236) (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F00LogH1 = N3.frac (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669) (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295) := rfl
  have hInt19 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13207192106156917213849 : Int) * (146924534848850985784828986147973263969229164488310827822990977662615691412226738393907017227701669 : Int) * (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) = (1940460556856521631282253603441828308912733027555188353857831472325202785291975219820171252349539973560765903921247213981 : Int) * 969415655437181291547289 * 437164930063331350481057000774481115528931291256094460025369839573492450420924157109967275231073295 := rfl
  have hBridge23 : ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH1) = N3.frac (1940460556856521631282253603441828308912733027555188353857831472325202785291975219820171252349539973560765903921247213981) (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 + (1940460556856521631282253603441828308912733027555188353857831472325202785291975219820171252349539973560765903921247213981 : Int) * 1) * (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) = (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236 : Int) * 1 * 423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH1)) = N3.frac (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236) (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236 : Int) * 423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 = (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236 : Int) * 423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F00LogY ^ 2) * q11EdgeS004G032082F00LogH1)) = q11EdgeS004G032082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 0 5 q11EdgeS004G032082F00LogH1 q11EdgeS004G032082F00LogH0 q11EdgeS004G032082F00LogH1_exact hBridge32
theorem q11EdgeS004G032082F00LogP0_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F00LogP0 := by
  have hBridge1 : q11EdgeS004G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082F00LogP1_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F00LogP1 := by
  have hBridge1 : q11EdgeS004G032082F00LogP1 = N3.frac (13207192106156917213849) (969415655437181291547289) := rfl
  have hBridge2 : q11EdgeS004G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt4 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge8 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge10 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13207192106156917213849 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 1 * 969415655437181291547289 := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogP0 * (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13207192106156917213849 : Int) * 969415655437181291547289 = (13207192106156917213849 : Int) * 969415655437181291547289 := rfl
  have hBridge19 : (q11EdgeS004G032082F00LogP0 * (q11EdgeS004G032082F00LogY ^ 2)) = q11EdgeS004G032082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 0 q11EdgeS004G032082F00LogP0 q11EdgeS004G032082F00LogP1 q11EdgeS004G032082F00LogP0_exact hBridge19
theorem q11EdgeS004G032082F00LogP2_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F00LogP2 := by
  have hBridge1 : q11EdgeS004G032082F00LogP2 = N3.frac (174429923328933586812108676363990132797394801) (939766713006699801389249740497545704439723249521) := rfl
  have hBridge2 : q11EdgeS004G032082F00LogP1 = N3.frac (13207192106156917213849) (969415655437181291547289) := rfl
  have hBridge3 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt4 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge8 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge10 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge9.trans hBridge8
  have hInt11 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (939766713006699801389249740497545704439723249521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13207192106156917213849 : Int) * (13207192106156917213849 : Int) * (939766713006699801389249740497545704439723249521 : Int) = (174429923328933586812108676363990132797394801 : Int) * 969415655437181291547289 * 969415655437181291547289 := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogP1 * (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (174429923328933586812108676363990132797394801) (939766713006699801389249740497545704439723249521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939766713006699801389249740497545704439723249521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939766713006699801389249740497545704439723249521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174429923328933586812108676363990132797394801 : Int) * 939766713006699801389249740497545704439723249521 = (174429923328933586812108676363990132797394801 : Int) * 939766713006699801389249740497545704439723249521 := rfl
  have hBridge19 : (q11EdgeS004G032082F00LogP1 * (q11EdgeS004G032082F00LogY ^ 2)) = q11EdgeS004G032082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 1 q11EdgeS004G032082F00LogP1 q11EdgeS004G032082F00LogP2 q11EdgeS004G032082F00LogP1_exact hBridge19
theorem q11EdgeS004G032082F00LogP3_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F00LogP3 := by
  have hBridge1 : q11EdgeS004G032082F00LogP3 = N3.frac (2303729506467447966723818361299513527895280884563735614578597799049) (911024564047435332697548942558527817636523836578752584200417609118098569) := rfl
  have hBridge2 : q11EdgeS004G032082F00LogP2 = N3.frac (174429923328933586812108676363990132797394801) (939766713006699801389249740497545704439723249521) := rfl
  have hBridge3 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt4 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge8 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge10 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge9.trans hBridge8
  have hInt11 : (939766713006699801389249740497545704439723249521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (911024564047435332697548942558527817636523836578752584200417609118098569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174429923328933586812108676363990132797394801 : Int) * (13207192106156917213849 : Int) * (911024564047435332697548942558527817636523836578752584200417609118098569 : Int) = (2303729506467447966723818361299513527895280884563735614578597799049 : Int) * 939766713006699801389249740497545704439723249521 * 969415655437181291547289 := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogP2 * (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (2303729506467447966723818361299513527895280884563735614578597799049) (911024564047435332697548942558527817636523836578752584200417609118098569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911024564047435332697548942558527817636523836578752584200417609118098569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (911024564047435332697548942558527817636523836578752584200417609118098569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2303729506467447966723818361299513527895280884563735614578597799049 : Int) * 911024564047435332697548942558527817636523836578752584200417609118098569 = (2303729506467447966723818361299513527895280884563735614578597799049 : Int) * 911024564047435332697548942558527817636523836578752584200417609118098569 := rfl
  have hBridge19 : (q11EdgeS004G032082F00LogP2 * (q11EdgeS004G032082F00LogY ^ 2)) = q11EdgeS004G032082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 2 q11EdgeS004G032082F00LogP2 q11EdgeS004G032082F00LogP3 q11EdgeS004G032082F00LogP2_exact hBridge19
theorem q11EdgeS004G032082F00LogP4_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F00LogP4 := by
  have hBridge1 : q11EdgeS004G032082F00LogP4 = N3.frac (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601) (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441) := rfl
  have hBridge2 : q11EdgeS004G032082F00LogP3 = N3.frac (2303729506467447966723818361299513527895280884563735614578597799049) (911024564047435332697548942558527817636523836578752584200417609118098569) := rfl
  have hBridge3 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt4 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge8 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge10 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge9.trans hBridge8
  have hInt11 : (911024564047435332697548942558527817636523836578752584200417609118098569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2303729506467447966723818361299513527895280884563735614578597799049 : Int) * (13207192106156917213849 : Int) * (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 : Int) = (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601 : Int) * 911024564047435332697548942558527817636523836578752584200417609118098569 * 969415655437181291547289 := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogP3 * (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601) (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601 : Int) * 883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 = (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601 : Int) * 883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 := rfl
  have hBridge19 : (q11EdgeS004G032082F00LogP3 * (q11EdgeS004G032082F00LogY ^ 2)) = q11EdgeS004G032082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 3 q11EdgeS004G032082F00LogP3 q11EdgeS004G032082F00LogP4 q11EdgeS004G032082F00LogP3_exact hBridge19
theorem q11EdgeS004G032082F00LogP5_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F00LogP5 := by
  have hBridge1 : q11EdgeS004G032082F00LogP5 = N3.frac (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249) (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449) := rfl
  have hBridge2 : q11EdgeS004G032082F00LogP4 = N3.frac (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601) (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441) := rfl
  have hBridge3 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt4 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge8 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge10 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge9.trans hBridge8
  have hInt11 : (883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30425798152537649547697168304684472608980633003059278480174524952652054380045932661829601 : Int) * (13207192106156917213849 : Int) * (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 : Int) = (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249 : Int) * 883161474875416869658701011665618415209962204557766585909838059744429192769543751737307626729441 * 969415655437181291547289 := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogP4 * (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249) (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249 : Int) * 856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 = (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249 : Int) * 856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 := rfl
  have hBridge19 : (q11EdgeS004G032082F00LogP4 * (q11EdgeS004G032082F00LogY ^ 2)) = q11EdgeS004G032082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 4 q11EdgeS004G032082F00LogP4 q11EdgeS004G032082F00LogP5 q11EdgeS004G032082F00LogP4_exact hBridge19
theorem q11EdgeS004G032082F00LogP6_exact : (q11EdgeS004G032082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F00LogP6 := by
  have hBridge1 : q11EdgeS004G032082F00LogP6 = N3.frac (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401) (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761) := rfl
  have hBridge2 : q11EdgeS004G032082F00LogP5 = N3.frac (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249) (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449) := rfl
  have hBridge3 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hInt4 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge8 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge10 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge9.trans hBridge8
  have hInt11 : (856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401839361183718960449368771188281984146460159081740773540257103329463426011662654785566318578268675299715344249 : Int) * (13207192106156917213849 : Int) * (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 : Int) = (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401 : Int) * 856150560023219962329082639336649777802449410104941229708514918706015888105822566574125372249567026261137477813460035449 * 969415655437181291547289 := rfl
  have hBridge15 : (q11EdgeS004G032082F00LogP5 * (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401) (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401 : Int) * 829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 = (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401 : Int) * 829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 := rfl
  have hBridge19 : (q11EdgeS004G032082F00LogP5 * (q11EdgeS004G032082F00LogY ^ 2)) = q11EdgeS004G032082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00LogY ^ 2) 5 q11EdgeS004G032082F00LogP5 q11EdgeS004G032082F00LogP6 q11EdgeS004G032082F00LogP5_exact hBridge19
def q11EdgeS004G032082F00LogPositive : QI := ⟨((2028521984041 : Rat) / 1099511627776), ((2028521984047 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F00LogPositive_exact : logPos q11EdgeS004G032082F00LogArgument q11EdgeS004G032082F00LogK = q11EdgeS004G032082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082F00LogArgument q11EdgeS004G032082F00LogK q11EdgeS004G032082F00LogDown q11EdgeS004G032082F00LogUp q11EdgeS004G032082F00LogY q11EdgeS004G032082F00LogH0 q11EdgeS004G032082F00LogP6 q11EdgeS004G032082F00LogPositive
    q11EdgeS004G032082F00LogDown_exact q11EdgeS004G032082F00LogUp_exact q11EdgeS004G032082F00LogY_exact q11EdgeS004G032082F00LogH0_exact q11EdgeS004G032082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F00LogDown = N3.frac (434833265595) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082F00LogUp = N3.frac (869666531191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082F00LogY = N3.frac (-114922548293) (984589079483) := rfl
  have hBridge7 : q11EdgeS004G032082F00LogH0 = N3.frac (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236) (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255) := rfl
  have hBridge8 : q11EdgeS004G032082F00LogP6 = N3.frac (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401) (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434833265595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434833265594 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984589079483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984589079482 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114922548293 : Int) * 1 < (0 : Int) * 984589079483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114922548292 rfl
  have hBridge16 : q11EdgeS004G032082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082F00LogY) = N3.frac (114922548293) (984589079483) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114922548293) (984589079483))
  have hInt18 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114922548293 : Int) * (425734987768350402984178160075083468321125191029501097059572716231803067397674145674012230515885217972823817421583964761236 : Int) * (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) = (-48926549691828013483895225916144664394140445398186690214525225779094572995474740842099187596534467266126676719212597930827554424370148 : Int) * 984589079483 * 423794527211493881352895906471641640012212458001945908705714884759477864612382170454192059263535677999263051517662717547255 := rfl
  have hBridge22 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0) = N3.frac (-48926549691828013483895225916144664394140445398186690214525225779094572995474740842099187596534467266126676719212597930827554424370148) (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-48926549691828013483895225916144664394140445398186690214525225779094572995474740842099187596534467266126676719212597930827554424370148 : Int) * (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) = (-97853099383656026967790451832289328788280890796373380429050451558189145990949481684198375193068934532253353438425195861655108848740296 : Int) * 1 * 417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) = N3.frac (-97853099383656026967790451832289328788280890796373380429050451558189145990949481684198375193068934532253353438425195861655108848740296) (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (817175219995682112504440919537989356440415547689794518145514483237526869082105419786014866369336994782745566252634963875381568464070420785248714805128587563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114922548293 : Int) * (5307169638968751383141240625414747633326759754817095069558205364736114881930536780540830863435424964816395525978648675236346985304401 : Int) * (817175219995682112504440919537989356440415547689794518145514483237526869082105419786014866369336994782745566252634963875381568464070420785248714805128587563 : Int) = (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * 984589079483 * 829965756297819602580209049314214854927971197575698917249976836484683431127112189461548637448789946303050576684551601995519538664550313999847761 := rfl
  have hBridge32 : ((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) = N3.frac (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493) (817175219995682112504440919537989356440415547689794518145514483237526869082105419786014866369336994782745566252634963875381568464070420785248714805128587563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984589079483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114922548293 : Int) * (-114922548293 : Int) * (969415655437181291547289 : Int) = (13207192106156917213849 : Int) * 984589079483 * 984589079483 := rfl
  have hBridge37 : (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) = N3.frac (13207192106156917213849) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082F00LogY ^ 2) = (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogY) := pow_two q11EdgeS004G032082F00LogY
  have hBridge39 : (q11EdgeS004G032082F00LogY ^ 2) = N3.frac (13207192106156917213849) (969415655437181291547289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 969415655437181291547289 - (13207192106156917213849 : Int) * 1) * (969415655437181291547289 : Int) = (956208463331024374333440 : Int) * 1 * 969415655437181291547289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2)) = N3.frac (956208463331024374333440) (969415655437181291547289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (817175219995682112504440919537989356440415547689794518145514483237526869082105419786014866369336994782745566252634963875381568464070420785248714805128587563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969415655437181291547289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (806042131671451535604375224697684068640964396118298674003406293999497690444665077951058867862572611190589266774844613596110582490970539450205132613463572480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (956208463331024374333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * 969415655437181291547289 * (806042131671451535604375224697684068640964396118298674003406293999497690444665077951058867862572611190589266774844613596110582490970539450205132613463572480 : Int) = (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * 817175219995682112504440919537989356440415547689794518145514483237526869082105419786014866369336994782745566252634963875381568464070420785248714805128587563 * (956208463331024374333440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))) = N3.frac (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493) (806042131671451535604375224697684068640964396118298674003406293999497690444665077951058867862572611190589266774844613596110582490970539450205132613463572480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (806042131671451535604375224697684068640964396118298674003406293999497690444665077951058867862572611190589266774844613596110582490970539450205132613463572480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * (403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 : Int) = (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * 1 * 806042131671451535604375224697684068640964396118298674003406293999497690444665077951058867862572611190589266774844613596110582490970539450205132613463572480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2)))) = N3.frac (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493) (403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G032082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G032082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869666531191 : Int) * 549755813888 - (434833265595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G032082F00LogUp - q11EdgeS004G032082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869666531190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434833265595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (869666531190 : Int) = (1 : Int) * 1099511627776 * (434833265595 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082F00LogUp - q11EdgeS004G032082F00LogDown) / q11EdgeS004G032082F00LogDown) = N3.frac (1) (869666531190) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-97853099383656026967790451832289328788280890796373380429050451558189145990949481684198375193068934532253353438425195861655108848740296 : Int) * 403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 - (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * 417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165) * (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) = (-3118932059814251739738743749264887371304683918937179942050110249029438592090638328266929664499699578960045664099580182581418137645799683566763971729144213877 : Int) * 417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 * 403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) = N3.frac (-3118932059814251739738743749264887371304683918937179942050110249029438592090638328266929664499699578960045664099580182581418137645799683566763971729144213877) (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3118932059814251739738743749264887371304683918937179942050110249029438592090638328266929664499699578960045664099580182581418137645799683566763971729144213877 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920) * (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 : Int) = (2340031297085303526619191543978568158891742640838868949081659631593549328529340350552006699259515640304000780190962911212699599077644924600941322254684881361193344635239067 : Int) * 13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogK : Rat) * L2.lo)) = N3.frac (2340031297085303526619191543978568158891742640838868949081659631593549328529340350552006699259515640304000780190962911212699599077644924600941322254684881361193344635239067) (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-97853099383656026967790451832289328788280890796373380429050451558189145990949481684198375193068934532253353438425195861655108848740296 : Int) * 403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 + (609913459133529705546959771814159858045402004172176447513275050203297841719858106233116377561502513406090040712470388466729559607549985227937493 : Int) * 417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165) * (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) = (-3118932059773997451435930788698788026364949368306183409774746603493562438777220670713419029488313898040986498214778239894395092006995532632665672704100339339 : Int) * 417263463437097955498534599229232504783476724902360719675317774326785736578419861811294559648772776109222703046149141185520032003469165 * 403021065835725767802187612348842034320482198059149337001703146999748845222332538975529433931286305595294633387422306798055291245485269725102566306731786240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) = N3.frac (-3118932059773997451435930788698788026364949368306183409774746603493562438777220670713419029488313898040986498214778239894395092006995532632665672704100339339) (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869666531190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3118932059773997451435930788698788026364949368306183409774746603493562438777220670713419029488313898040986498214778239894395092006995532632665672704100339339 : Int) * 869666531190 + (1 : Int) * 13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920) * (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) = (-3118932059758704583772758287604262846805576394096261736433879803841718056235217017120641777257177049340278655484758044621316221477883680206359339501161221771 : Int) * 13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 * 869666531190 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogUp - q11EdgeS004G032082F00LogDown) / q11EdgeS004G032082F00LogDown)) = N3.frac (-3118932059758704583772758287604262846805576394096261736433879803841718056235217017120641777257177049340278655484758044621316221477883680206359339501161221771) (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3118932059758704583772758287604262846805576394096261736433879803841718056235217017120641777257177049340278655484758044621316221477883680206359339501161221771 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920) * (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 : Int) = (2340031297090600916222413870941836570100040761190989688733717105996508801206436710062358168577861039300196041438027452286883643426673589355180605440766389407227695418049893 : Int) * 13299695172578950337472191207511787132575912535951928121056203850991711892336973786192471319732448084644722901784936124335824611101013900928384688122148945920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogUp - q11EdgeS004G032082F00LogDown) / q11EdgeS004G032082F00LogDown)) + ((q11EdgeS004G032082F00LogK : Rat) * L2.hi)) = N3.frac (2340031297090600916222413870941836570100040761190989688733717105996508801206436710062358168577861039300196041438027452286883643426673589355180605440766389407227695418049893) (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2028521984041 : Int) * 1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 ≤ (2340031297085303526619191543978568158891742640838868949081659631593549328529340350552006699259515640304000780190962911212699599077644924600941322254684881361193344635239067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 632906779906108499805679166307024614995237278950672011259765349398986168166682887607696831928006673030872575449591176925705497520722222487024302759264957749463528077524992 rfl
  have hInt115 : (2340031297085303526619191543978568158891742640838868949081659631593549328529340350552006699259515640304000780190962911212699599077644924600941322254684881361193344635239067 : Int) * 1099511627776 < ((2028521984041 : Int)+1) * 1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635450990305964858489016803037284918369622543890202481486225771034030789339208319724196261155608447346164749626029104707273381559193196226391290208927042250536471922475007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogK : Rat) * L2.lo))) = N3.frac (2028521984041) 1099511627776 := root129_rdn_cert (2028521984041 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2028521984047 : Int)-1) * 1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 < (2340031297090600916222413870941836570100040761190989688733717105996508801206436710062358168577861039300196041438027452286883643426673589355180605440766389407227695418049893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115659394448381202541945088422666255212366913269121095835233302186716059067469203035502155816779195643191208277999941968292570538578381451852756626375128569174664012627967 rfl
  have hInt119 : (2340031297090600916222413870941836570100040761190989688733717105996508801206436710062358168577861039300196041438027452286883643426673589355180605440766389407227695418049893 : Int) * 1099511627776 ≤ (2028521984047 : Int) * 1268357770212073358294695969344309533364859822840874492745991120433016957505891207331893093083615120377037325075620281632978879079915418713415592968192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1152698375763692155752750880921643278152492909571753396910757818246300898438422004296390937266835924733846116797620339664686308541337037261562836341816871430825335987372032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogUp - q11EdgeS004G032082F00LogDown) / q11EdgeS004G032082F00LogDown)) + ((q11EdgeS004G032082F00LogK : Rat) * L2.hi))) = N3.frac (2028521984047) 1099511627776 := root129_rup_cert (2028521984047 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082F00LogPositive.lo = N3.frac (2028521984041) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082F00LogPositive.hi = N3.frac (2028521984047) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2028521984041 : Int) * 1099511627776 = (2028521984041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogK : Rat) * L2.lo))) = q11EdgeS004G032082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2028521984047 : Int) * 1099511627776 = (2028521984047 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082F00LogY * q11EdgeS004G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F00LogY) * q11EdgeS004G032082F00LogP6) / ((1 : Rat) - (q11EdgeS004G032082F00LogY ^ 2))))) + ((q11EdgeS004G032082F00LogUp - q11EdgeS004G032082F00LogDown) / q11EdgeS004G032082F00LogDown)) + ((q11EdgeS004G032082F00LogK : Rat) * L2.hi))) = q11EdgeS004G032082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082F00LogValue : QI := ⟨((2028521984041 : Rat) / 1099511627776), ((2028521984047 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F00LogValue_exact : logI q11EdgeS004G032082F00LogArgument = q11EdgeS004G032082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082F00LogArgument q11EdgeS004G032082F00LogK q11EdgeS004G032082F00LogPositive q11EdgeS004G032082F00LogValue q11EdgeS004G032082F00LogK_exact q11EdgeS004G032082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F00LogArgument = N3.frac (1035054689101155788082544481269929395570761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (1035054689101155788082544481269929395570761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035054689101155788082544481269929395570760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F00LogPositive.lo = N3.frac (2028521984041) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082F00LogPositive.hi = N3.frac (2028521984047) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082F00LogValue.lo = N3.frac (2028521984041) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082F00LogValue.hi = N3.frac (2028521984047) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2028521984041 : Int) * 1099511627776 = (2028521984041 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082F00LogPositive.lo = q11EdgeS004G032082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2028521984047 : Int) * 1099511627776 = (2028521984047 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082F00LogPositive.hi = q11EdgeS004G032082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082F00AtanMagnitude : Rat := ((134344656471358743867 : Rat) / 55453389087500000000)
def q11EdgeS004G032082F00AtanReduced : Rat := ((55453389087500000000 : Rat) / 134344656471358743867)
def q11EdgeS004G032082F00AtanRatio : Rat := ((-23437878296358743867 : Rat) / 324142702030217487734)
def q11EdgeS004G032082F00AtanDown : Rat := ((-39751349569 : Rat) / 549755813888)
def q11EdgeS004G032082F00AtanUp : Rat := ((-79502699137 : Rat) / 1099511627776)
def q11EdgeS004G032082F00AtanIndex : Nat := 2
theorem q11EdgeS004G032082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082F00AtanArgument = q11EdgeS004G032082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082F00AtanArgument = N3.frac (134344656471358743867) (55453389087500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt5 : (0 : Int) * 55453389087500000000 ≤ (134344656471358743867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134344656471358743867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082F00AtanMagnitude = N3.frac (134344656471358743867) (55453389087500000000) := rfl
  have hInt8 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (134344656471358743867 : Int) * 55453389087500000000 = (134344656471358743867 : Int) * 55453389087500000000 := rfl
  have hBridge11 : q11EdgeS004G032082F00AtanArgument = q11EdgeS004G032082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082F00AtanMagnitude = q11EdgeS004G032082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G032082F00AtanMagnitude = N3.frac (134344656471358743867) (55453389087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt5 : (1 : Int) * 55453389087500000000 < (134344656471358743867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78891267383858743866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (55453389087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 55453389087500000000 * (134344656471358743867 : Int) = (55453389087500000000 : Int) * 1 * (134344656471358743867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082F00AtanMagnitude) = N3.frac (55453389087500000000) (134344656471358743867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082F00AtanReduced = N3.frac (55453389087500000000) (134344656471358743867) := rfl
  have hInt14 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (55453389087500000000 : Int) * 134344656471358743867 = (55453389087500000000 : Int) * 134344656471358743867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082F00AtanMagnitude) = q11EdgeS004G032082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082F00AtanIndex_exact : atIdx q11EdgeS004G032082F00AtanReduced = q11EdgeS004G032082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G032082F00AtanReduced = N3.frac (55453389087500000000) (134344656471358743867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (134344656471358743867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134344656471358743866 rfl
  have hInt12 : (1 : Int) * 134344656471358743867 ≤ (55453389087500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309282456228641256133 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (134344656471358743867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134344656471358743866 rfl
  have hInt24 : (3 : Int) * 134344656471358743867 ≤ (55453389087500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40593143285923768399 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (134344656471358743867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134344656471358743866 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (55453389087500000000 : Int) * 8 < (5 : Int) * 134344656471358743867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228096169656793719334 rfl
  have hBridge37 : q11EdgeS004G032082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G032082F00AtanIndex]
theorem q11EdgeS004G032082F00AtanRatio_exact : (q11EdgeS004G032082F00AtanReduced - (q11EdgeS004G032082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082F00AtanReduced * ((q11EdgeS004G032082F00AtanIndex : Rat) / 4)) = q11EdgeS004G032082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G032082F00AtanReduced = N3.frac (55453389087500000000) (134344656471358743867) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G032082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268689312942717487734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((55453389087500000000 : Int) * 2 - (1 : Int) * 134344656471358743867) * (268689312942717487734 : Int) = (-23437878296358743867 : Int) * 134344656471358743867 * 2 := rfl
  have hBridge16 : (q11EdgeS004G032082F00AtanReduced - ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-23437878296358743867) (268689312942717487734) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55453389087500000000 : Int) * (1 : Int) * (134344656471358743867 : Int) = (27726694543750000000 : Int) * 134344656471358743867 * 2 := rfl
  have hBridge22 : (q11EdgeS004G032082F00AtanReduced * ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (27726694543750000000) (134344656471358743867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 134344656471358743867 + (27726694543750000000 : Int) * 1) * (134344656471358743867 : Int) = (162071351015108743867 : Int) * 1 * 134344656471358743867 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082F00AtanReduced * ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (162071351015108743867) (134344656471358743867) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268689312942717487734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (134344656471358743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324142702030217487734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162071351015108743867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-23437878296358743867 : Int) * 134344656471358743867 * (324142702030217487734 : Int) = (-23437878296358743867 : Int) * 268689312942717487734 * (162071351015108743867 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082F00AtanReduced - ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F00AtanReduced * ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23437878296358743867) (324142702030217487734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082F00AtanRatio = N3.frac (-23437878296358743867) (324142702030217487734) := rfl
  have hInt35 : (324142702030217487734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (324142702030217487734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-23437878296358743867 : Int) * 324142702030217487734 = (-23437878296358743867 : Int) * 324142702030217487734 := rfl
  have hBridge38 : ((q11EdgeS004G032082F00AtanReduced - ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F00AtanReduced * ((q11EdgeS004G032082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082F00AtanDown_exact : rdn q11EdgeS004G032082F00AtanRatio = q11EdgeS004G032082F00AtanDown := by
  have hBridge1 : q11EdgeS004G032082F00AtanRatio = N3.frac (-23437878296358743867) (324142702030217487734) := rfl
  have hInt2 : 0 < (324142702030217487734 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79502699138 : Int) * 324142702030217487734 ≤ (-23437878296358743867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41578509166580523500 rfl
  have hInt4 : (-23437878296358743867 : Int) * 1099511627776 < ((-79502699138 : Int)+1) * 324142702030217487734 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282564192863636964233 rfl
  have hBridge5 : (rdn q11EdgeS004G032082F00AtanRatio) = N3.frac (-79502699138) 1099511627776 := root129_rdn_cert (-79502699138 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79502699138 : Int) * 549755813888 = (-39751349569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082F00AtanRatio) = q11EdgeS004G032082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082F00AtanUp_exact : rup q11EdgeS004G032082F00AtanRatio = q11EdgeS004G032082F00AtanUp := by
  have hBridge1 : q11EdgeS004G032082F00AtanRatio = N3.frac (-23437878296358743867) (324142702030217487734) := rfl
  have hInt2 : 0 < (324142702030217487734 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79502699137 : Int)-1) * 324142702030217487734 < (-23437878296358743867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41578509166580523499 rfl
  have hInt4 : (-23437878296358743867 : Int) * 1099511627776 ≤ (-79502699137 : Int) * 324142702030217487734 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282564192863636964234 rfl
  have hBridge5 : (rup q11EdgeS004G032082F00AtanRatio) = N3.frac (-79502699137) 1099511627776 := root129_rup_cert (-79502699137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F00AtanUp = N3.frac (-79502699137) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79502699137 : Int) * 1099511627776 = (-79502699137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082F00AtanRatio) = q11EdgeS004G032082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082F00AtanH0 : Rat := ((8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G032082F00AtanH1 : Rat := ((9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G032082F00AtanH2 : Rat := ((19060482467646934060581052978782848217054751538910133854639932684317723717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G032082F00AtanH3 : Rat := ((9006425257803337027590599363205033716717026675519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G032082F00AtanH4 : Rat := ((3310324475807218702070135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G032082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F00AtanP1 : Rat := ((1580169792556836485761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G032082F00AtanP2 : Rat := ((2496936573309115652076007535298660355749121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G032082F00AtanP3 : Rat := ((3945583747073443418294450705692040792241795726819302610204766081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G032082F00AtanP4 : Rat := ((6234692251128668683006205667780002382017636041614726072658409539349661513157092272641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G032082F00AtanP5 : Rat := ((9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G032082F00AtanP6 : Rat := ((15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G032082F00AtanH6_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 6 0 = q11EdgeS004G032082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082F00AtanH5_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 5 1 = q11EdgeS004G032082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1580169792556836485761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH6)) = q11EdgeS004G032082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F00AtanDown ^ 2) 5 0 q11EdgeS004G032082F00AtanH6 q11EdgeS004G032082F00AtanH5 q11EdgeS004G032082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_322c1ce26cce27d4 : q11EdgeS004G032082F00AtanH4 = N3.frac (3310324475807218702070135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanH4_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 4 2 = q11EdgeS004G032082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH4 = N3.frac (3310324475807218702070135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_322c1ce26cce27d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1580169792556836485761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1580169792556836485761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH5) = N3.frac (-1580169792556836485761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1580169792556836485761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310324475807218702070135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH5)) = N3.frac (3310324475807218702070135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310324475807218702070135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310324475807218702070135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH5)) = q11EdgeS004G032082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F00AtanDown ^ 2) 4 1 q11EdgeS004G032082F00AtanH5 q11EdgeS004G032082F00AtanH4 q11EdgeS004G032082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bf17464b4a920dda : q11EdgeS004G032082F00AtanH3 = N3.frac (9006425257803337027590599363205033716717026675519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanH3_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 3 3 = q11EdgeS004G032082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH3 = N3.frac (9006425257803337027590599363205033716717026675519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bf17464b4a920dda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F00AtanH4 = N3.frac (3310324475807218702070135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_322c1ce26cce27d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1580169792556836485761 : Int) * (3310324475807218702070135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5230874740232111256385791318138209629150847735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH4) = N3.frac (-5230874740232111256385791318138209629150847735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5230874740232111256385791318138209629150847735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006425257803337027590599363205033716717026675519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH4)) = N3.frac (9006425257803337027590599363205033716717026675519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006425257803337027590599363205033716717026675519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006425257803337027590599363205033716717026675519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH4)) = q11EdgeS004G032082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F00AtanDown ^ 2) 3 2 q11EdgeS004G032082F00AtanH4 q11EdgeS004G032082F00AtanH3 q11EdgeS004G032082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_013335af66b064ba : q11EdgeS004G032082F00AtanH2 = N3.frac (19060482467646934060581052978782848217054751538910133854639932684317723717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanH2_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 2 4 = q11EdgeS004G032082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH2 = N3.frac (19060482467646934060581052978782848217054751538910133854639932684317723717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_013335af66b064ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F00AtanH3 = N3.frac (9006425257803337027590599363205033716717026675519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bf17464b4a920dda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1580169792556836485761 : Int) * (9006425257803337027590599363205033716717026675519 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14231681131301751637618054289813267427944506389235535254116892810784959 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH3) = N3.frac (-14231681131301751637618054289813267427944506389235535254116892810784959) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14231681131301751637618054289813267427944506389235535254116892810784959 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19060482467646934060581052978782848217054751538910133854639932684317723717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH3)) = N3.frac (19060482467646934060581052978782848217054751538910133854639932684317723717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19060482467646934060581052978782848217054751538910133854639932684317723717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19060482467646934060581052978782848217054751538910133854639932684317723717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH3)) = q11EdgeS004G032082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F00AtanDown ^ 2) 2 3 q11EdgeS004G032082F00AtanH3 q11EdgeS004G032082F00AtanH2 q11EdgeS004G032082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ea6491f4b798e48 : q11EdgeS004G032082F00AtanH1 = N3.frac (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanH1_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 1 5 = q11EdgeS004G032082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH1 = N3.frac (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ea6491f4b798e48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F00AtanH2 = N3.frac (19060482467646934060581052978782848217054751538910133854639932684317723717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_013335af66b064ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1580169792556836485761 : Int) * (19060482467646934060581052978782848217054751538910133854639932684317723717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-30118798626934874598139750025824321098717379688178338512432266252280152067758441534541202493637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH2) = N3.frac (-30118798626934874598139750025824321098717379688178338512432266252280152067758441534541202493637) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-30118798626934874598139750025824321098717379688178338512432266252280152067758441534541202493637 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH2)) = N3.frac (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH2)) = q11EdgeS004G032082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F00AtanDown ^ 2) 1 4 q11EdgeS004G032082F00AtanH2 q11EdgeS004G032082F00AtanH1 q11EdgeS004G032082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0cc5c0765e61b2eb : q11EdgeS004G032082F00AtanH0 = N3.frac (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanH0_exact : hsum (-q11EdgeS004G032082F00AtanDown ^ 2) 0 6 = q11EdgeS004G032082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge8 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (-1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F00AtanH0 = N3.frac (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cc5c0765e61b2eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F00AtanH1 = N3.frac (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ea6491f4b798e48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1580169792556836485761 : Int) * (9606853961094358661207524588356334633456453414538126150897071862789375251356615915014369775677243 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15180460430826295616968617892246825708141619749625226151910805771648558724446841186146270419337040832147745885901236923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH1) = N3.frac (-15180460430826295616968617892246825708141619749625226151910805771648558724446841186146270419337040832147745885901236923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15180460430826295616968617892246825708141619749625226151910805771648558724446841186146270419337040832147745885901236923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH1)) = N3.frac (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F00AtanDown ^ 2)) * q11EdgeS004G032082F00AtanH1)) = q11EdgeS004G032082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F00AtanDown ^ 2) 0 5 q11EdgeS004G032082F00AtanH1 q11EdgeS004G032082F00AtanH0 q11EdgeS004G032082F00AtanH1_exact hBridge33
theorem q11EdgeS004G032082F00AtanP0_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4764956cedfe21e7 : q11EdgeS004G032082F00AtanP1 = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanP1_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP1 = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4764956cedfe21e7
  have hBridge2 : q11EdgeS004G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge10 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1580169792556836485761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00AtanP0 * (q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1580169792556836485761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1580169792556836485761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F00AtanP0 * (q11EdgeS004G032082F00AtanDown ^ 2)) = q11EdgeS004G032082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00AtanDown ^ 2) 0 q11EdgeS004G032082F00AtanP0 q11EdgeS004G032082F00AtanP1 q11EdgeS004G032082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94219335f09332a7 : q11EdgeS004G032082F00AtanP2 = N3.frac (2496936573309115652076007535298660355749121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanP2_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP2 = N3.frac (2496936573309115652076007535298660355749121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94219335f09332a7
  have hBridge2 : q11EdgeS004G032082F00AtanP1 = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4764956cedfe21e7
  have hBridge3 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge10 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1580169792556836485761 : Int) * (1580169792556836485761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2496936573309115652076007535298660355749121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00AtanP1 * (q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (2496936573309115652076007535298660355749121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2496936573309115652076007535298660355749121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2496936573309115652076007535298660355749121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F00AtanP1 * (q11EdgeS004G032082F00AtanDown ^ 2)) = q11EdgeS004G032082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00AtanDown ^ 2) 1 q11EdgeS004G032082F00AtanP1 q11EdgeS004G032082F00AtanP2 q11EdgeS004G032082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d60cf2dc06b2576 : q11EdgeS004G032082F00AtanP3 = N3.frac (3945583747073443418294450705692040792241795726819302610204766081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanP3_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP3 = N3.frac (3945583747073443418294450705692040792241795726819302610204766081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d60cf2dc06b2576
  have hBridge2 : q11EdgeS004G032082F00AtanP2 = N3.frac (2496936573309115652076007535298660355749121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94219335f09332a7
  have hBridge3 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge10 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2496936573309115652076007535298660355749121 : Int) * (1580169792556836485761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3945583747073443418294450705692040792241795726819302610204766081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00AtanP2 * (q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (3945583747073443418294450705692040792241795726819302610204766081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3945583747073443418294450705692040792241795726819302610204766081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3945583747073443418294450705692040792241795726819302610204766081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F00AtanP2 * (q11EdgeS004G032082F00AtanDown ^ 2)) = q11EdgeS004G032082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00AtanDown ^ 2) 2 q11EdgeS004G032082F00AtanP2 q11EdgeS004G032082F00AtanP3 q11EdgeS004G032082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9f575c47c66e04e1 : q11EdgeS004G032082F00AtanP4 = N3.frac (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanP4_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP4 = N3.frac (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f575c47c66e04e1
  have hBridge2 : q11EdgeS004G032082F00AtanP3 = N3.frac (3945583747073443418294450705692040792241795726819302610204766081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d60cf2dc06b2576
  have hBridge3 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge10 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3945583747073443418294450705692040792241795726819302610204766081 : Int) * (1580169792556836485761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00AtanP3 * (q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F00AtanP3 * (q11EdgeS004G032082F00AtanDown ^ 2)) = q11EdgeS004G032082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00AtanDown ^ 2) 3 q11EdgeS004G032082F00AtanP3 q11EdgeS004G032082F00AtanP4 q11EdgeS004G032082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9aaa0ec75843278c : q11EdgeS004G032082F00AtanP5 = N3.frac (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanP5_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP5 = N3.frac (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9aaa0ec75843278c
  have hBridge2 : q11EdgeS004G032082F00AtanP4 = N3.frac (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f575c47c66e04e1
  have hBridge3 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge10 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6234692251128668683006205667780002382017636041614726072658409539349661513157092272641 : Int) * (1580169792556836485761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00AtanP4 * (q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F00AtanP4 * (q11EdgeS004G032082F00AtanDown ^ 2)) = q11EdgeS004G032082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00AtanDown ^ 2) 4 q11EdgeS004G032082F00AtanP4 q11EdgeS004G032082F00AtanP5 q11EdgeS004G032082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cccee174ddde94c1 : q11EdgeS004G032082F00AtanP6 = N3.frac (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanP6_exact : (q11EdgeS004G032082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G032082F00AtanP6 = N3.frac (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cccee174ddde94c1
  have hBridge2 : q11EdgeS004G032082F00AtanP5 = N3.frac (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9aaa0ec75843278c
  have hBridge3 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39751349569 : Int) * (-39751349569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1580169792556836485761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F00AtanDown ^ 2) = (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanDown) := pow_two q11EdgeS004G032082F00AtanDown
  have hBridge10 : (q11EdgeS004G032082F00AtanDown ^ 2) = N3.frac (1580169792556836485761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9851872361121704280982655900048819130753729277084954516507094707050740363390832122155205186102623326364801 : Int) * (1580169792556836485761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F00AtanP5 * (q11EdgeS004G032082F00AtanDown ^ 2)) = N3.frac (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F00AtanP5 * (q11EdgeS004G032082F00AtanDown ^ 2)) = q11EdgeS004G032082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F00AtanDown ^ 2) 5 q11EdgeS004G032082F00AtanP5 q11EdgeS004G032082F00AtanP6 q11EdgeS004G032082F00AtanP5_exact hBridge19
def q11EdgeS004G032082F00AtanSeries : QI := ⟨((-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601 : Rat) / (45045 * 2 ^ 507)), ((-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G032082F00AtanShifted : QI := ⟨((704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G032082F00AtanPositive : QI := ⟨((424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603 : Rat) / (859165191650390625 * 2 ^ 507)), ((2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G032082F00AtanValue : QI := ⟨((648343732631 : Rat) / 549755813888), ((81042966579 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_d43d2a4af47f52e7 : q11EdgeS004G032082F00AtanSeries.lo = N3.frac (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22e279410e4fee53 : q11EdgeS004G032082F00AtanSeries.hi = N3.frac (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanSeries_exact : atser q11EdgeS004G032082F00AtanRatio = q11EdgeS004G032082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082F00AtanRatio q11EdgeS004G032082F00AtanDown q11EdgeS004G032082F00AtanUp q11EdgeS004G032082F00AtanH0 q11EdgeS004G032082F00AtanP6 q11EdgeS004G032082F00AtanSeries
    q11EdgeS004G032082F00AtanDown_exact q11EdgeS004G032082F00AtanUp_exact q11EdgeS004G032082F00AtanH0_exact q11EdgeS004G032082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F00AtanDown = N3.frac (-39751349569) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082F00AtanUp = N3.frac (-79502699137) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082F00AtanH0 = N3.frac (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cc5c0765e61b2eb
  have hBridge7 : q11EdgeS004G032082F00AtanP6 = N3.frac (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cccee174ddde94c1
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-39751349569 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39751349568 rfl
  have hBridge11 : q11EdgeS004G032082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-39751349569 : Int) * (8722608433681613414498031314715600971706341360868792226932302739553882701322774584001081414263941851673130077244538279237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-346735457000785368487630935453568508044214853849938537355615942698142754371503631189615541972434855377747741224955613433951721598853 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanH0) = N3.frac (-346735457000785368487630935453568508044214853849938537355615942698142754371503631189615541972434855377747741224955613433951721598853) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082F00AtanDown) = N3.frac (39751349569) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39751349569) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (39751349569 : Int) * (15567631105170114324098808265033166730864238108102456314475641508983004814763433661836696227307521917519482481247471967928098561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) = N3.frac (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) / (13 : Rat)) = N3.frac (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-346735457000785368487630935453568508044214853849938537355615942698142754371503631189615541972434855377747741224955613433951721598853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanH0) - (((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) / (13 : Rat))) = N3.frac (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-346735457000785368487630935453568508044214853849938537355615942698142754371503631189615541972434855377747741224955613433951721598853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (618834346022855017708945888239639810097645270516031952224272620559110078071671343530412246323764787406446133480039745394638202555796870209 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1362326701268412110553625426869854063165703993967274131089200193064115609946347133188863127107953591893932986488367406296595794624684345949025520653788978231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanH0) + (((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) / (13 : Rat))) = N3.frac (-1362326701268412110553625426869854063165703993967274131089200193064115609946347133188863127107953591893932986488367406296595794624684345949025520653788978231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79502699137 : Int) * 549755813888 - (-39751349569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G032082F00AtanUp - q11EdgeS004G032082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1362326701268412110553625426869854063165703993967274131089200193064115609946347133188863127107953591893932986488367406296595794624684345949025520653788978231 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanH0) + (((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F00AtanUp - q11EdgeS004G032082F00AtanDown)) = N3.frac (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082F00AtanSeries.lo = N3.frac (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d43d2a4af47f52e7
  have hBridge53 : q11EdgeS004G032082F00AtanSeries.hi = N3.frac (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22e279410e4fee53
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanH0) - (((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) / (13 : Rat))) = q11EdgeS004G032082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082F00AtanDown * q11EdgeS004G032082F00AtanH0) + (((-q11EdgeS004G032082F00AtanDown) * q11EdgeS004G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F00AtanUp - q11EdgeS004G032082F00AtanDown)) = q11EdgeS004G032082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_65535d2a48367d15 : q11EdgeS004G032082F00AtanShifted.lo = N3.frac (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b95db24814271f71 : q11EdgeS004G032082F00AtanShifted.hi = N3.frac (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanShifted_exact : atanS q11EdgeS004G032082F00AtanReduced = q11EdgeS004G032082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082F00AtanReduced q11EdgeS004G032082F00AtanRatio q11EdgeS004G032082F00AtanIndex q11EdgeS004G032082F00AtanSeries q11EdgeS004G032082F00AtanShifted
    q11EdgeS004G032082F00AtanIndex_exact q11EdgeS004G032082F00AtanRatio_exact q11EdgeS004G032082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082F00AtanSeries.lo = N3.frac (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d43d2a4af47f52e7
  have hBridge9 : q11EdgeS004G032082F00AtanSeries.hi = N3.frac (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22e279410e4fee53
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1362326701268416399075643365255126786160709494671158107770924869165544524155607607821704163790364257650800010178344132968300811300119930791769232326099526601 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G032082F00AtanSeries.lo) = N3.frac (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1362326701251246685327919388043855033964528069132991220525681684093113324149676616834476366566166581589673343441383226107098265165660242669670840378932796471 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G032082F00AtanSeries.hi) = N3.frac (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082F00AtanShifted.lo = N3.frac (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65535d2a48367d15
  have hBridge21 : q11EdgeS004G032082F00AtanShifted.hi = N3.frac (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b95db24814271f71
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G032082F00AtanSeries.lo) = q11EdgeS004G032082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G032082F00AtanSeries.hi) = q11EdgeS004G032082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fbda644f8b326e8f : q11EdgeS004G032082F00AtanPositive.lo = N3.frac (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6570776be576b35b : q11EdgeS004G032082F00AtanPositive.hi = N3.frac (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F00AtanPositive_exact : atanP q11EdgeS004G032082F00AtanMagnitude = q11EdgeS004G032082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082F00AtanMagnitude q11EdgeS004G032082F00AtanReduced q11EdgeS004G032082F00AtanShifted q11EdgeS004G032082F00AtanPositive
    q11EdgeS004G032082F00AtanReduced_exact q11EdgeS004G032082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F00AtanMagnitude = N3.frac (134344656471358743867) (55453389087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt7 : (1 : Int) * 55453389087500000000 < (134344656471358743867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78891267383858743866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082F00AtanShifted.lo = N3.frac (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65535d2a48367d15
  have hBridge24 : q11EdgeS004G032082F00AtanShifted.hi = N3.frac (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b95db24814271f71
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (140921891906050910784798327314834158600309612679235227441765921940525433968092684599196793573989481891950801420289194612006755316040037271882112616628954706767767340523493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F00AtanShifted.hi) = N3.frac (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (704609459528617122420066545608646595313957590777639418331692634307822743528346592835295399600012193278696036090809651800121586854101648067754021598667851089127994618568839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F00AtanShifted.lo) = N3.frac (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082F00AtanPositive.lo = N3.frac (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbda644f8b326e8f
  have hBridge46 : q11EdgeS004G032082F00AtanPositive.hi = N3.frac (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6570776be576b35b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F00AtanShifted.hi) = q11EdgeS004G032082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F00AtanShifted.lo) = q11EdgeS004G032082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082F00AtanValue_exact : atanI q11EdgeS004G032082F00AtanArgument = q11EdgeS004G032082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082F00AtanArgument q11EdgeS004G032082F00AtanMagnitude q11EdgeS004G032082F00AtanPositive q11EdgeS004G032082F00AtanValue
    q11EdgeS004G032082F00AtanMagnitude_exact q11EdgeS004G032082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F00AtanArgument = N3.frac (134344656471358743867) (55453389087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (55453389087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453389087499999999 rfl
  have hInt7 : (0 : Int) * 55453389087500000000 ≤ (134344656471358743867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134344656471358743867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F00AtanPositive.lo = N3.frac (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbda644f8b326e8f
  have hBridge10 : q11EdgeS004G032082F00AtanPositive.hi = N3.frac (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6570776be576b35b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1296687465262 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6634327771727492246714394152883875125524551789547473867561540341620941698955504598156418931326744066890698335978503923248195359958613873455883426983353553964986875772928 rfl
  have hInt13 : (424541315575894815044619852076410920914569118129649698287916263769255258272744758091443000071027299150204394526924015700742981389519828338642881816442699202985282457624603 : Int) * 1099511627776 < ((1296687465262 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 353350730657671215113500766720161056055136192751492207387992316288970725437393531839140703404660445285798976191672725077264967045093650604296029476491846446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G032082F00AtanPositive.lo) = N3.frac (1296687465262) 1099511627776 := root129_rdn_cert (1296687465262 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1296687465264 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33621334859218364323544330561721471628667359170376548957279595478122343685461050552387528049744185730613570802637270272958759617111032476523844765664816577758799956279295 rfl
  have hInt17 : (2122706577881111506736023977808313769944441442288611333596234812854606709707229467033668360303480437843012371703656079497444338536888960709883779626816725071581052194758521 : Int) * 1099511627776 ≤ (1296687465264 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1766303957287775172477531473803503184274636363534821857320489687674835991996284131634098083630191761032834801835618874729607052408150289912235719751711183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G032082F00AtanPositive.hi) = N3.frac (1296687465264) 1099511627776 := root129_rup_cert (1296687465264 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082F00AtanValue.lo = N3.frac (648343732631) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G032082F00AtanValue.hi = N3.frac (81042966579) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1296687465262 : Int) * 549755813888 = (648343732631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082F00AtanPositive.lo) = q11EdgeS004G032082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1296687465264 : Int) * 68719476736 = (81042966579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082F00AtanPositive.hi) = q11EdgeS004G032082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082F00 : EV := ⟨⟨((130786797127 : Rat) / 137438953472), ((523147188513 : Rat) / 549755813888)⟩, ⟨((2028521984041 : Rat) / 2199023255552), ((2028521984047 : Rat) / 2199023255552)⟩, ⟨((648343732631 : Rat) / 549755813888), ((81042966579 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G032082F00AtU_exact : edge q11EdgeS004G032082F00U q11EdgeS004G032082Y = q11EdgeS004G032082F00 := by
  refine q11Edge082_exact q11EdgeS004G032082F00U q11EdgeS004G032082Y q11EdgeS004G032082F00LogArgument q11EdgeS004G032082F00AtanArgument q11EdgeS004G032082F00LogValue q11EdgeS004G032082F00AtanValue q11EdgeS004G032082F00
    q11EdgeS004G032082F00LogArgument_exact q11EdgeS004G032082F00AtanArgument_exact q11EdgeS004G032082F00LogValue_exact q11EdgeS004G032082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F00U = N3.frac (940412595299511207069) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (940412595299511207069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940412595299511207069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082F00LogValue.lo = N3.frac (2028521984041) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082F00LogValue.hi = N3.frac (2028521984047) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2028521984041 : Int) * (2199023255552 : Int) = (2028521984041 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) = N3.frac (2028521984041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2028521984047 : Int) * (2199023255552 : Int) = (2028521984047 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) = N3.frac (2028521984047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082F00AtanValue.lo = N3.frac (648343732631) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G032082F00AtanValue.hi = N3.frac (81042966579) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2028521984041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-170501271511 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) - (1 : Rat)) = N3.frac (-170501271511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (940412595299511207069 : Int) * (-170501271511 : Int) * (889385433519327007098860994560000 : Int) = (-160341543243526122682058911511259 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) - (1 : Rat))) = N3.frac (-160341543243526122682058911511259) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (648343732631 : Int) * (1389664739873948448591970304 : Int) = (1572937505476264946559296875 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.lo) = N3.frac (1572937505476264946559296875) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-160341543243526122682058911511259 : Int) * 1389664739873948448591970304 + (1572937505476264946559296875 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (846338460261283443115891088488741 : Int) * 889385433519327007098860994560000 * 1389664739873948448591970304 := rfl
  have hBridge57 : ((q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.lo)) = N3.frac (846338460261283443115891088488741) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2028521984047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-170501271505 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) - (1 : Rat)) = N3.frac (-170501271505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (940412595299511207069 : Int) * (-170501271505 : Int) * (177877086703865401419772198912000 : Int) = (-32068308647576729422052368853769 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) - (1 : Rat))) = N3.frac (-32068308647576729422052368853769) (177877086703865401419772198912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173708092484243556073996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (81042966579 : Int) * (173708092484243556073996288 : Int) = (196617188184836379041484375 : Int) * 80889133961984681 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.hi) = N3.frac (196617188184836379041484375) (173708092484243556073996288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173708092484243556073996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (177877086703865401419772198912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32068308647576729422052368853769 : Int) * 173708092484243556073996288 + (196617188184836379041484375 : Int) * 177877086703865401419772198912000) * (177877086703865401419772198912000 : Int) = (169267692053695722716427631146231 : Int) * 177877086703865401419772198912000 * 173708092484243556073996288 := rfl
  have hBridge77 : ((q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.hi)) = N3.frac (169267692053695722716427631146231) (177877086703865401419772198912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1046294377016 : Int) * 889385433519327007098860994560000 ≤ (846338460261283443115891088488741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107913523184738290650707725910016 rfl
  have hInt80 : (846338460261283443115891088488741 : Int) * 1099511627776 < ((1046294377016 : Int)+1) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781471910334588716448153268649983 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.lo))) = N3.frac (1046294377016) 1099511627776 := root129_rdn_cert (1046294377016 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (177877086703865401419772198912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1046294377026 : Int)-1) * 177877086703865401419772198912000 < (169267692053695722716427631146231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2923642595981799250740700512255 rfl
  have hInt84 : (169267692053695722716427631146231 : Int) * 1099511627776 ≤ (1046294377026 : Int) * 177877086703865401419772198912000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174953444107883602169031498399744 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.hi))) = N3.frac (1046294377026) 1099511627776 := root129_rup_cert (1046294377026 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082F00.g.lo = N3.frac (130786797127) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1046294377016 : Int) * 137438953472 = (130786797127 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.lo))) = q11EdgeS004G032082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082F00.g.hi = N3.frac (523147188513) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1046294377026 : Int) * 549755813888 = (523147188513 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F00AtanValue.hi))) = q11EdgeS004G032082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082F00.l.lo = N3.frac (2028521984041) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2028521984041 : Int) * 2199023255552 = (2028521984041 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.lo) = q11EdgeS004G032082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082F00.l.hi = N3.frac (2028521984047) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2028521984047 : Int) * 2199023255552 = (2028521984047 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F00LogValue.hi) = q11EdgeS004G032082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082F00.a.lo = N3.frac (648343732631) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (648343732631 : Int) * 549755813888 = (648343732631 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G032082F00AtanValue.lo = q11EdgeS004G032082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082F00.a.hi = N3.frac (81042966579) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (81042966579 : Int) * 68719476736 = (81042966579 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G032082F00AtanValue.hi = q11EdgeS004G032082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082F00_exact : edge (q11EdgeS004G032082X + frequencyEdge 0) q11EdgeS004G032082Y = q11EdgeS004G032082F00 := by
  rw [q11EdgeS004G032082F00U_exact]
  exact q11EdgeS004G032082F00AtU_exact

end Li2Lean.P0.Q11Data
end
