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
def q11EdgeS004G032082F02U : Rat := ((1749303934919358017069 : Rat) / 404445669809923405000)
def q11EdgeS004G032082F02LogArgument : Rat := ((3210743096427543088921857112441043695350761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082F02AtanArgument : Rat := ((1749303934919358017069 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082F02U_exact : q11EdgeS004G032082X + frequencyEdge 2 = q11EdgeS004G032082F02U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 2 + (5 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (1749303934919358017069 : Int) * 404445669809923405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G032082X + frequencyEdge 2) = N3.frac (1749303934919358017069) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082F02U = N3.frac (1749303934919358017069) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1749303934919358017069 : Int) * 404445669809923405000 = (1749303934919358017069 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X + frequencyEdge 2) = q11EdgeS004G032082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082F02LogArgument_exact : q11EdgeS004G032082F02U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082F02LogArgument := by
  have hBridge1 : q11EdgeS004G032082F02U = N3.frac (1749303934919358017069) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1749303934919358017069 : Int) * (1749303934919358017069 : Int) * (163576299827997588403941811966794025000000 : Int) = (3060064256724349548871700862441043695350761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082F02U * q11EdgeS004G032082F02U) = N3.frac (3060064256724349548871700862441043695350761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02U ^ 2) = (q11EdgeS004G032082F02U * q11EdgeS004G032082F02U) := pow_two q11EdgeS004G032082F02U
  have hBridge8 : (q11EdgeS004G032082F02U ^ 2) = N3.frac (3060064256724349548871700862441043695350761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3060064256724349548871700862441043695350761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (3210743096427543088921857112441043695350761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082F02U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (3210743096427543088921857112441043695350761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082F02LogArgument = N3.frac (3210743096427543088921857112441043695350761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3210743096427543088921857112441043695350761 : Int) * 163576299827997588403941811966794025000000 = (3210743096427543088921857112441043695350761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082F02U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082F02AtanArgument_exact : q11EdgeS004G032082F02U / q11EdgeS004G032082Y = q11EdgeS004G032082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G032082F02U = N3.frac (1749303934919358017069) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1749303934919358017069 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (1749303934919358017069 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082F02U / q11EdgeS004G032082Y) = N3.frac (1749303934919358017069) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082F02AtanArgument = N3.frac (1749303934919358017069) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1749303934919358017069 : Int) * 388173723612500000000 = (1749303934919358017069 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082F02U / q11EdgeS004G032082Y) = q11EdgeS004G032082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082F02LogK : Int := 4
def q11EdgeS004G032082F02LogDown : Rat := ((674427119797 : Rat) / 549755813888)
def q11EdgeS004G032082F02LogUp : Rat := ((1348854239595 : Rat) / 1099511627776)
def q11EdgeS004G032082F02LogY : Rat := ((124671305909 : Rat) / 1224182933685)
theorem q11EdgeS004G032082F02LogK_exact : logRed q11EdgeS004G032082F02LogArgument = q11EdgeS004G032082F02LogK := by
  have hBridge1 : q11EdgeS004G032082F02LogArgument = N3.frac (3210743096427543088921857112441043695350761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19315670130000453669150571026458206589159 : Int) * 3210743096427543088921857112441043695350761 + (379135941991492390476792925708353165997037 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082F02LogArgument.num = (3210743096427543088921857112441043695350761 : Int) ∧ q11EdgeS004G032082F02LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-19315670130000453669150571026458206589159) (379135941991492390476792925708353165997037) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3210743096427543088921857112441043695350761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3210743096427543088921857112441043695350761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3210743096427543088921857112441043695350761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5234441594495922828926137982937408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3210743096427543088921857112441043695350761 : Int) * 1 * (5234441594495922828926137982937408800000000 : Int) = (3210743096427543088921857112441043695350761 : Int) * 163576299827997588403941811966794025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082F02LogArgument / pow2z (5 : Int)) = N3.frac (3210743096427543088921857112441043695350761) (5234441594495922828926137982937408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5234441594495922828926137982937408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5234441594495922828926137982937408799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3210743096427543088921857112441043695350761 : Int) * 3 ≤ (4 : Int) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11305537088701062048938980594426504113947717 rfl
  have hBridge42 : (q11EdgeS004G032082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5234441594495922828926137982937408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5234441594495922828926137982937408799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (3210743096427543088921857112441043695350761 : Int) * 3 < (2 : Int) * 5234441594495922828926137982937408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 836653899709216391086704628551686513947716 rfl
  have hBridge46 : (q11EdgeS004G032082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G032082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3210743096427543088921857112441043695350761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G032082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G032082F02LogDown_exact : rdn (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK) = q11EdgeS004G032082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogArgument = N3.frac (3210743096427543088921857112441043695350761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2617220797247961414463068991468704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3210743096427543088921857112441043695350761 : Int) * 1 * (2617220797247961414463068991468704400000000 : Int) = (3210743096427543088921857112441043695350761 : Int) * 163576299827997588403941811966794025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK) = N3.frac (3210743096427543088921857112441043695350761) (2617220797247961414463068991468704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2617220797247961414463068991468704400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1348854239594 : Int) * 2617220797247961414463068991468704400000000 ≤ (3210743096427543088921857112441043695350761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2100990568614628281855267597095456790337536 rfl
  have hInt18 : (3210743096427543088921857112441043695350761 : Int) * 1099511627776 < ((1348854239594 : Int)+1) * 2617220797247961414463068991468704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516230228633333132607801394373247609662463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK)) = N3.frac (1348854239594) 1099511627776 := root129_rdn_cert (1348854239594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F02LogDown = N3.frac (674427119797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1348854239594 : Int) * 549755813888 = (674427119797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK)) = q11EdgeS004G032082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F02LogUp_exact : rup (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK) = q11EdgeS004G032082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogArgument = N3.frac (3210743096427543088921857112441043695350761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2617220797247961414463068991468704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3210743096427543088921857112441043695350761 : Int) * 1 * (2617220797247961414463068991468704400000000 : Int) = (3210743096427543088921857112441043695350761 : Int) * 163576299827997588403941811966794025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK) = N3.frac (3210743096427543088921857112441043695350761) (2617220797247961414463068991468704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2617220797247961414463068991468704400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1348854239595 : Int)-1) * 2617220797247961414463068991468704400000000 < (3210743096427543088921857112441043695350761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100990568614628281855267597095456790337535 rfl
  have hInt18 : (3210743096427543088921857112441043695350761 : Int) * 1099511627776 ≤ (1348854239595 : Int) * 2617220797247961414463068991468704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516230228633333132607801394373247609662464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK)) = N3.frac (1348854239595) 1099511627776 := root129_rup_cert (1348854239595 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F02LogUp = N3.frac (1348854239595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1348854239595 : Int) * 1099511627776 = (1348854239595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082F02LogArgument / pow2z q11EdgeS004G032082F02LogK)) = q11EdgeS004G032082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F02LogY_exact : logCoordinate q11EdgeS004G032082F02LogDown = q11EdgeS004G032082F02LogY := by
  have hBridge1 : q11EdgeS004G032082F02LogDown = N3.frac (674427119797) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((674427119797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (124671305909 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082F02LogDown - (1 : Rat)) = N3.frac (124671305909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((674427119797 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1224182933685 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082F02LogDown + (1 : Rat)) = N3.frac (1224182933685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124671305909 : Int) * 549755813888 * (1224182933685 : Int) = (124671305909 : Int) * 549755813888 * (1224182933685 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082F02LogDown - (1 : Rat)) / (q11EdgeS004G032082F02LogDown + (1 : Rat))) = N3.frac (124671305909) (1224182933685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082F02LogDown = ((q11EdgeS004G032082F02LogDown - (1 : Rat)) / (q11EdgeS004G032082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082F02LogDown = N3.frac (124671305909) (1224182933685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt23 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124671305909 : Int) * 1224182933685 = (124671305909 : Int) * 1224182933685 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082F02LogDown = q11EdgeS004G032082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082F02LogH0 : Rat := ((584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732 : Rat) / 582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125)
def q11EdgeS004G032082F02LogH1 : Rat := ((130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447 : Rat) / 388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125)
def q11EdgeS004G032082F02LogH2 : Rat := ((52219186796755466727450350346921550319172327013455560350138347492565791712 : Rat) / 259160404693805920308831971224404917193371841519209086046305456673457703125)
def q11EdgeS004G032082F02LogH3 : Rat := ((24905583792398180631209972966498876332971760091527 : Rat) / 172932256354669706075205578295709858249243238248125)
def q11EdgeS004G032082F02LogH4 : Rat := ((1847194313003915923257556 : Rat) / 16484862406381744184471475)
def q11EdgeS004G032082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F02LogP1 : Rat := ((15542934517055458316281 : Rat) / 1498623855125613107679225)
def q11EdgeS004G032082F02LogP2 : Rat := ((241582813401473993245760391567398723429670961 : Rat) / 2245873459151554624353319198645582574665496600625)
def q11EdgeS004G032082F02LogP3 : Rat := ((3754905849145138084371026804153376787854656605411859174214899216041 : Rat) / 3365719541477998965049765860057206716797036902846871247354616320434515625)
def q11EdgeS004G032082F02LogP4 : Rat := ((58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521 : Rat) / 5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625)
def q11EdgeS004G032082F02LogP5 : Rat := ((907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401 : Rat) / 7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625)
def q11EdgeS004G032082F02LogP6 : Rat := ((14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681 : Rat) / 11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625)
theorem q11EdgeS004G032082F02LogH6_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 6 0 = q11EdgeS004G032082F02LogH6 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082F02LogH5_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 5 1 = q11EdgeS004G032082F02LogH5 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15542934517055458316281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1498623855125613107679225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH6)) = q11EdgeS004G032082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 5 0 q11EdgeS004G032082F02LogH6 q11EdgeS004G032082F02LogH5 q11EdgeS004G032082F02LogH6_exact hBridge32
theorem q11EdgeS004G032082F02LogH4_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 4 2 = q11EdgeS004G032082F02LogH4 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH4 = N3.frac (1847194313003915923257556) (16484862406381744184471475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16484862406381744184471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15542934517055458316281 : Int) * (1 : Int) * (16484862406381744184471475 : Int) = (15542934517055458316281 : Int) * 1498623855125613107679225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH5) = N3.frac (15542934517055458316281) (16484862406381744184471475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16484862406381744184471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16484862406381744184471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16484862406381744184471475 + (15542934517055458316281 : Int) * 9) * (16484862406381744184471475 : Int) = (1847194313003915923257556 : Int) * 9 * 16484862406381744184471475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH5)) = N3.frac (1847194313003915923257556) (16484862406381744184471475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16484862406381744184471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16484862406381744184471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1847194313003915923257556 : Int) * 16484862406381744184471475 = (1847194313003915923257556 : Int) * 16484862406381744184471475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH5)) = q11EdgeS004G032082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 4 1 q11EdgeS004G032082F02LogH5 q11EdgeS004G032082F02LogH4 q11EdgeS004G032082F02LogH5_exact hBridge32
theorem q11EdgeS004G032082F02LogH3_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 3 3 = q11EdgeS004G032082F02LogH3 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH3 = N3.frac (24905583792398180631209972966498876332971760091527) (172932256354669706075205578295709858249243238248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F02LogH4 = N3.frac (1847194313003915923257556) (16484862406381744184471475) := rfl
  have hInt19 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16484862406381744184471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24704608050667100867886511185101408321320462606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15542934517055458316281 : Int) * (1847194313003915923257556 : Int) * (24704608050667100867886511185101408321320462606875 : Int) = (28710820247297109046208825913924001664471069236 : Int) * 1498623855125613107679225 * 16484862406381744184471475 := rfl
  have hBridge23 : ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH4) = N3.frac (28710820247297109046208825913924001664471069236) (24704608050667100867886511185101408321320462606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24704608050667100867886511185101408321320462606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172932256354669706075205578295709858249243238248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24704608050667100867886511185101408321320462606875 + (28710820247297109046208825913924001664471069236 : Int) * 7) * (172932256354669706075205578295709858249243238248125 : Int) = (24905583792398180631209972966498876332971760091527 : Int) * 7 * 24704608050667100867886511185101408321320462606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH4)) = N3.frac (24905583792398180631209972966498876332971760091527) (172932256354669706075205578295709858249243238248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172932256354669706075205578295709858249243238248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172932256354669706075205578295709858249243238248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24905583792398180631209972966498876332971760091527 : Int) * 172932256354669706075205578295709858249243238248125 = (24905583792398180631209972966498876332971760091527 : Int) * 172932256354669706075205578295709858249243238248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH4)) = q11EdgeS004G032082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 3 2 q11EdgeS004G032082F02LogH4 q11EdgeS004G032082F02LogH3 q11EdgeS004G032082F02LogH4_exact hBridge32
theorem q11EdgeS004G032082F02LogH2_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 2 4 = q11EdgeS004G032082F02LogH2 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH2 = N3.frac (52219186796755466727450350346921550319172327013455560350138347492565791712) (259160404693805920308831971224404917193371841519209086046305456673457703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F02LogH3 = N3.frac (24905583792398180631209972966498876332971760091527) (172932256354669706075205578295709858249243238248125) := rfl
  have hInt19 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172932256354669706075205578295709858249243238248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15542934517055458316281 : Int) * (24905583792398180631209972966498876332971760091527 : Int) * (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) = (387105857994282665683956102040566880497958709613743140877256157874251087 : Int) * 1498623855125613107679225 * 172932256354669706075205578295709858249243238248125 := rfl
  have hBridge23 : ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH3) = N3.frac (387105857994282665683956102040566880497958709613743140877256157874251087) (259160404693805920308831971224404917193371841519209086046305456673457703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259160404693805920308831971224404917193371841519209086046305456673457703125 + (387105857994282665683956102040566880497958709613743140877256157874251087 : Int) * 5) * (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) = (52219186796755466727450350346921550319172327013455560350138347492565791712 : Int) * 5 * 259160404693805920308831971224404917193371841519209086046305456673457703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH3)) = N3.frac (52219186796755466727450350346921550319172327013455560350138347492565791712) (259160404693805920308831971224404917193371841519209086046305456673457703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52219186796755466727450350346921550319172327013455560350138347492565791712 : Int) * 259160404693805920308831971224404917193371841519209086046305456673457703125 = (52219186796755466727450350346921550319172327013455560350138347492565791712 : Int) * 259160404693805920308831971224404917193371841519209086046305456673457703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH3)) = q11EdgeS004G032082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 2 3 q11EdgeS004G032082F02LogH3 q11EdgeS004G032082F02LogH2 q11EdgeS004G032082F02LogH3_exact hBridge32
theorem q11EdgeS004G032082F02LogH1_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 1 5 = q11EdgeS004G032082F02LogH1 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH1 = N3.frac (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447) (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F02LogH2 = N3.frac (52219186796755466727450350346921550319172327013455560350138347492565791712) (259160404693805920308831971224404917193371841519209086046305456673457703125) := rfl
  have hInt19 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259160404693805920308831971224404917193371841519209086046305456673457703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15542934517055458316281 : Int) * (52219186796755466727450350346921550319172327013455560350138347492565791712 : Int) * (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) = (811639400915857195583844165749296602701279761820945467821396905576177300471226720076965264463072 : Int) * 1498623855125613107679225 * 259160404693805920308831971224404917193371841519209086046305456673457703125 := rfl
  have hBridge23 : ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH2) = N3.frac (811639400915857195583844165749296602701279761820945467821396905576177300471226720076965264463072) (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 + (811639400915857195583844165749296602701279761820945467821396905576177300471226720076965264463072 : Int) * 3) * (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) = (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447 : Int) * 3 * 388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH2)) = N3.frac (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447) (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447 : Int) * 388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 = (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447 : Int) * 388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH2)) = q11EdgeS004G032082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 1 4 q11EdgeS004G032082F02LogH2 q11EdgeS004G032082F02LogH1 q11EdgeS004G032082F02LogH2_exact hBridge32
theorem q11EdgeS004G032082F02LogH0_exact : hsum (q11EdgeS004G032082F02LogY ^ 2) 0 6 = q11EdgeS004G032082F02LogH0 := by
  have hBridge1 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt2 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge6 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge8 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F02LogH0 = N3.frac (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732) (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F02LogH1 = N3.frac (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447) (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125) := rfl
  have hInt19 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15542934517055458316281 : Int) * (130272960993631012774263554314650588853863006800354200061804208413677585630551819122291687857822447 : Int) * (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) = (2024824102066926804684416092345332375743115911735291451886319861298665448144029652023267722948982256176459543625667359607 : Int) * 1498623855125613107679225 * 388383964778145466736039130446703876753485181115599763781948434524304224990241777206644167780078125 := rfl
  have hBridge23 : ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH1) = N3.frac (2024824102066926804684416092345332375743115911735291451886319861298665448144029652023267722948982256176459543625667359607) (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 + (2024824102066926804684416092345332375743115911735291451886319861298665448144029652023267722948982256176459543625667359607 : Int) * 1) * (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) = (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732 : Int) * 1 * 582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH1)) = N3.frac (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732) (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732 : Int) * 582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 = (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732 : Int) * 582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F02LogY ^ 2) * q11EdgeS004G032082F02LogH1)) = q11EdgeS004G032082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 0 5 q11EdgeS004G032082F02LogH1 q11EdgeS004G032082F02LogH0 q11EdgeS004G032082F02LogH1_exact hBridge32
theorem q11EdgeS004G032082F02LogP0_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F02LogP0 := by
  have hBridge1 : q11EdgeS004G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082F02LogP1_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F02LogP1 := by
  have hBridge1 : q11EdgeS004G032082F02LogP1 = N3.frac (15542934517055458316281) (1498623855125613107679225) := rfl
  have hBridge2 : q11EdgeS004G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt4 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge8 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge10 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15542934517055458316281 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1 * 1498623855125613107679225 := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogP0 * (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15542934517055458316281 : Int) * 1498623855125613107679225 = (15542934517055458316281 : Int) * 1498623855125613107679225 := rfl
  have hBridge19 : (q11EdgeS004G032082F02LogP0 * (q11EdgeS004G032082F02LogY ^ 2)) = q11EdgeS004G032082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 0 q11EdgeS004G032082F02LogP0 q11EdgeS004G032082F02LogP1 q11EdgeS004G032082F02LogP0_exact hBridge19
theorem q11EdgeS004G032082F02LogP2_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F02LogP2 := by
  have hBridge1 : q11EdgeS004G032082F02LogP2 = N3.frac (241582813401473993245760391567398723429670961) (2245873459151554624353319198645582574665496600625) := rfl
  have hBridge2 : q11EdgeS004G032082F02LogP1 = N3.frac (15542934517055458316281) (1498623855125613107679225) := rfl
  have hBridge3 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt4 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge8 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge10 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge9.trans hBridge8
  have hInt11 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2245873459151554624353319198645582574665496600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15542934517055458316281 : Int) * (15542934517055458316281 : Int) * (2245873459151554624353319198645582574665496600625 : Int) = (241582813401473993245760391567398723429670961 : Int) * 1498623855125613107679225 * 1498623855125613107679225 := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogP1 * (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (241582813401473993245760391567398723429670961) (2245873459151554624353319198645582574665496600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2245873459151554624353319198645582574665496600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2245873459151554624353319198645582574665496600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241582813401473993245760391567398723429670961 : Int) * 2245873459151554624353319198645582574665496600625 = (241582813401473993245760391567398723429670961 : Int) * 2245873459151554624353319198645582574665496600625 := rfl
  have hBridge19 : (q11EdgeS004G032082F02LogP1 * (q11EdgeS004G032082F02LogY ^ 2)) = q11EdgeS004G032082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 1 q11EdgeS004G032082F02LogP1 q11EdgeS004G032082F02LogP2 q11EdgeS004G032082F02LogP1_exact hBridge19
theorem q11EdgeS004G032082F02LogP3_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F02LogP3 := by
  have hBridge1 : q11EdgeS004G032082F02LogP3 = N3.frac (3754905849145138084371026804153376787854656605411859174214899216041) (3365719541477998965049765860057206716797036902846871247354616320434515625) := rfl
  have hBridge2 : q11EdgeS004G032082F02LogP2 = N3.frac (241582813401473993245760391567398723429670961) (2245873459151554624353319198645582574665496600625) := rfl
  have hBridge3 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt4 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge8 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge10 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge9.trans hBridge8
  have hInt11 : (2245873459151554624353319198645582574665496600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365719541477998965049765860057206716797036902846871247354616320434515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241582813401473993245760391567398723429670961 : Int) * (15542934517055458316281 : Int) * (3365719541477998965049765860057206716797036902846871247354616320434515625 : Int) = (3754905849145138084371026804153376787854656605411859174214899216041 : Int) * 2245873459151554624353319198645582574665496600625 * 1498623855125613107679225 := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogP2 * (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (3754905849145138084371026804153376787854656605411859174214899216041) (3365719541477998965049765860057206716797036902846871247354616320434515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365719541477998965049765860057206716797036902846871247354616320434515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365719541477998965049765860057206716797036902846871247354616320434515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3754905849145138084371026804153376787854656605411859174214899216041 : Int) * 3365719541477998965049765860057206716797036902846871247354616320434515625 = (3754905849145138084371026804153376787854656605411859174214899216041 : Int) * 3365719541477998965049765860057206716797036902846871247354616320434515625 := rfl
  have hBridge19 : (q11EdgeS004G032082F02LogP2 * (q11EdgeS004G032082F02LogY ^ 2)) = q11EdgeS004G032082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 2 q11EdgeS004G032082F02LogP2 q11EdgeS004G032082F02LogP3 q11EdgeS004G032082F02LogP2_exact hBridge19
theorem q11EdgeS004G032082F02LogP4_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F02LogP4 := by
  have hBridge1 : q11EdgeS004G032082F02LogP4 = N3.frac (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521) (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625) := rfl
  have hBridge2 : q11EdgeS004G032082F02LogP3 = N3.frac (3754905849145138084371026804153376787854656605411859174214899216041) (3365719541477998965049765860057206716797036902846871247354616320434515625) := rfl
  have hBridge3 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt4 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge8 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge10 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge9.trans hBridge8
  have hInt11 : (3365719541477998965049765860057206716797036902846871247354616320434515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3754905849145138084371026804153376787854656605411859174214899216041 : Int) * (15542934517055458316281 : Int) * (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 : Int) = (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521 : Int) * 3365719541477998965049765860057206716797036902846871247354616320434515625 * 1498623855125613107679225 := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogP3 * (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521) (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521 : Int) * 5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 = (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521 : Int) * 5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 := rfl
  have hBridge19 : (q11EdgeS004G032082F02LogP3 * (q11EdgeS004G032082F02LogY ^ 2)) = q11EdgeS004G032082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 3 q11EdgeS004G032082F02LogP3 q11EdgeS004G032082F02LogP4 q11EdgeS004G032082F02LogP3_exact hBridge19
theorem q11EdgeS004G032082F02LogP5_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F02LogP5 := by
  have hBridge1 : q11EdgeS004G032082F02LogP5 = N3.frac (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401) (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625) := rfl
  have hBridge2 : q11EdgeS004G032082F02LogP4 = N3.frac (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521) (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625) := rfl
  have hBridge3 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt4 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge8 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge10 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge9.trans hBridge8
  have hInt11 : (5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58362255730971402430488958690364185905510195145773042345529450103031740347782740726663521 : Int) * (15542934517055458316281 : Int) * (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 : Int) = (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401 : Int) * 5043947594521369697870638057749400996798508845657139789375953695120834090782360742943430750390625 * 1498623855125613107679225 := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogP4 * (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401) (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401 : Int) * 7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 = (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401 : Int) * 7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 := rfl
  have hBridge19 : (q11EdgeS004G032082F02LogP4 * (q11EdgeS004G032082F02LogY ^ 2)) = q11EdgeS004G032082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 4 q11EdgeS004G032082F02LogP4 q11EdgeS004G032082F02LogP5 q11EdgeS004G032082F02LogP4_exact hBridge19
theorem q11EdgeS004G032082F02LogP6_exact : (q11EdgeS004G032082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F02LogP6 := by
  have hBridge1 : q11EdgeS004G032082F02LogP6 = N3.frac (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681) (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625) := rfl
  have hBridge2 : q11EdgeS004G032082F02LogP5 = N3.frac (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401) (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625) := rfl
  have hBridge3 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hInt4 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge8 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge10 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge9.trans hBridge8
  have hInt11 : (7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (907120719094133149213945346099204809199887873195664533303496642929083221728347887550509306967946682317483085401 : Int) * (15542934517055458316281 : Int) * (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 : Int) = (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681 : Int) * 7558980189153177868822061627948079409305555805901897480548923727251788984114822281733689167103542830781034621355947265625 * 1498623855125613107679225 := rfl
  have hBridge15 : (q11EdgeS004G032082F02LogP5 * (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681) (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681 : Int) * 11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 = (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681 : Int) * 11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 := rfl
  have hBridge19 : (q11EdgeS004G032082F02LogP5 * (q11EdgeS004G032082F02LogY ^ 2)) = q11EdgeS004G032082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02LogY ^ 2) 5 q11EdgeS004G032082F02LogP5 q11EdgeS004G032082F02LogP6 q11EdgeS004G032082F02LogP5_exact hBridge19
def q11EdgeS004G032082F02LogPositive : QI := ⟨((818305519165 : Rat) / 274877906944), ((3273222076663 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F02LogPositive_exact : logPos q11EdgeS004G032082F02LogArgument q11EdgeS004G032082F02LogK = q11EdgeS004G032082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082F02LogArgument q11EdgeS004G032082F02LogK q11EdgeS004G032082F02LogDown q11EdgeS004G032082F02LogUp q11EdgeS004G032082F02LogY q11EdgeS004G032082F02LogH0 q11EdgeS004G032082F02LogP6 q11EdgeS004G032082F02LogPositive
    q11EdgeS004G032082F02LogDown_exact q11EdgeS004G032082F02LogUp_exact q11EdgeS004G032082F02LogY_exact q11EdgeS004G032082F02LogH0_exact q11EdgeS004G032082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F02LogDown = N3.frac (674427119797) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082F02LogUp = N3.frac (1348854239595) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082F02LogY = N3.frac (124671305909) (1224182933685) := rfl
  have hBridge7 : q11EdgeS004G032082F02LogH0 = N3.frac (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732) (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125) := rfl
  have hBridge8 : q11EdgeS004G032082F02LogP6 = N3.frac (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681) (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (674427119797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674427119796 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1224182933685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224182933684 rfl
  have hInt15 : (0 : Int) * 1224182933685 ≤ (124671305909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124671305909 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G032082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124671305909 : Int) * (584066298666861622703983161444347446892270912966181397454153446859686417224985345345517333589921780226316125388033606812732 : Int) * (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) = (72816308192233664245100424473213174830389438358109515573591878176070740721668354867613000797851139421976924920391139122922737648033388 : Int) * 1224182933685 * 582041474564794695899298745352002114516527797054446106002267126998387751776841315693494065866972797970139665844407939453125 := rfl
  have hBridge21 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0) = N3.frac (72816308192233664245100424473213174830389438358109515573591878176070740721668354867613000797851139421976924920391139122922737648033388) (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (72816308192233664245100424473213174830389438358109515573591878176070740721668354867613000797851139421976924920391139122922737648033388 : Int) * (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) = (145632616384467328490200848946426349660778876716219031147183756352141481443336709735226001595702278843953849840782278245845475296066776 : Int) * 1 * 712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) = N3.frac (145632616384467328490200848946426349660778876716219031147183756352141481443336709735226001595702278843953849840782278245845475296066776) (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (13867627556258534596085442386147267101234711949519088010817962171586708394597789440321741628064642761689819797845165389699202379279576529704293799434814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124671305909 : Int) * (14099317935944370484855913129637475282705154086733817009657035594061991164753885598356826856813221468716503904879969293323036391713681 : Int) * (13867627556258534596085442386147267101234711949519088010817962171586708394597789440321741628064642761689819797845165389699202379279576529704293799434814453125 : Int) = (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * 1224182933685 * 11328068031886871595720028995927071333402316013286963168041808014225983254132649234737270187273238748385369995352799893087983814028803828369140625 := rfl
  have hBridge31 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) = N3.frac (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029) (13867627556258534596085442386147267101234711949519088010817962171586708394597789440321741628064642761689819797845165389699202379279576529704293799434814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1224182933685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (124671305909 : Int) * (124671305909 : Int) * (1498623855125613107679225 : Int) = (15542934517055458316281 : Int) * 1224182933685 * 1224182933685 := rfl
  have hBridge36 : (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) = N3.frac (15542934517055458316281) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G032082F02LogY ^ 2) = (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogY) := pow_two q11EdgeS004G032082F02LogY
  have hBridge38 : (q11EdgeS004G032082F02LogY ^ 2) = N3.frac (15542934517055458316281) (1498623855125613107679225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1498623855125613107679225 - (15542934517055458316281 : Int) * 1) * (1498623855125613107679225 : Int) = (1483080920608557649362944 : Int) * 1 * 1498623855125613107679225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2)) = N3.frac (1483080920608557649362944) (1498623855125613107679225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (13867627556258534596085442386147267101234711949519088010817962171586708394597789440321741628064642761689819797845165389699202379279576529704293799434814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1498623855125613107679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13723799853078290232994357381819887234052404582737985289590192772154829953364554546359042061563446027768905517333599018002592840118914300537890406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1483080920608557649362944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * 1498623855125613107679225 * (13723799853078290232994357381819887234052404582737985289590192772154829953364554546359042061563446027768905517333599018002592840118914300537890406400000000000 : Int) = (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * 13867627556258534596085442386147267101234711949519088010817962171586708394597789440321741628064642761689819797845165389699202379279576529704293799434814453125 * (1483080920608557649362944 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))) = N3.frac (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029) (13723799853078290232994357381819887234052404582737985289590192772154829953364554546359042061563446027768905517333599018002592840118914300537890406400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13723799853078290232994357381819887234052404582737985289590192772154829953364554546359042061563446027768905517333599018002592840118914300537890406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * (6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 : Int) = (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * 1 * 13723799853078290232994357381819887234052404582737985289590192772154829953364554546359042061563446027768905517333599018002592840118914300537890406400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2)))) = N3.frac (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029) (6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G032082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G032082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G032082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G032082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1348854239595 : Int) * 549755813888 - (674427119797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G032082F02LogUp - q11EdgeS004G032082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1348854239594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (674427119797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1348854239594 : Int) = (1 : Int) * 1099511627776 * (674427119797 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G032082F02LogUp - q11EdgeS004G032082F02LogDown) / q11EdgeS004G032082F02LogDown) = N3.frac (1) (1348854239594) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (176122098114504724656760919733355219503672525478470811216407473909320317734845116678274373123397557356367620805781187397699941448192733523569593548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((145632616384467328490200848946426349660778876716219031147183756352141481443336709735226001595702278843953849840782278245845475296066776 : Int) * 6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 - (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * 712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625) * (176122098114504724656760919733355219503672525478470811216407473909320317734845116678274373123397557356367620805781187397699941448192733523569593548800000000000 : Int) = (35997492462973003961042171793058633112152042146129493181570040749822160057192189408176406951038443998780740309381678106828989273080583026029872108402467005013 : Int) * 712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 * 6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) = N3.frac (35997492462973003961042171793058633112152042146129493181570040749822160057192189408176406951038443998780740309381678106828989273080583026029872108402467005013) (176122098114504724656760919733355219503672525478470811216407473909320317734845116678274373123397557356367620805781187397699941448192733523569593548800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G032082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (176122098114504724656760919733355219503672525478470811216407473909320317734845116678274373123397557356367620805781187397699941448192733523569593548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1719942364399460201726180856771047065465552006625691515785229237395706227879346842561273175033179271058277546931456908180663490705007163316109312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((35997492462973003961042171793058633112152042146129493181570040749822160057192189408176406951038443998780740309381678106828989273080583026029872108402467005013 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 176122098114504724656760919733355219503672525478470811216407473909320317734845116678274373123397557356367620805781187397699941448192733523569593548800000000000) * (1719942364399460201726180856771047065465552006625691515785229237395706227879346842561273175033179271058277546931456908180663490705007163316109312000000000000000000000 : Int) = (5120230814770088308854235263253303239702215263123766884736010735046826995867798735490763756074149648451258221031064423272178674181750384499697600683739603799570042541 : Int) * 176122098114504724656760919733355219503672525478470811216407473909320317734845116678274373123397557356367620805781187397699941448192733523569593548800000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogK : Rat) * L2.lo)) = N3.frac (5120230814770088308854235263253303239702215263123766884736010735046826995867798735490763756074149648451258221031064423272178674181750384499697600683739603799570042541) (1719942364399460201726180856771047065465552006625691515785229237395706227879346842561273175033179271058277546931456908180663490705007163316109312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((145632616384467328490200848946426349660778876716219031147183756352141481443336709735226001595702278843953849840782278245845475296066776 : Int) * 6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 + (1757780379500371079523902197572563255240560522198173219066179891721404044410686890129133468804308074602121531922283689694402821148075876691441029 : Int) * 712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625) * (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 : Int) = (21598495477837942012313914505084516054976460235939105173025728185040534374980332889473693326839043710107616874326752207280599901490937422509284002043576586701 : Int) * 712525239859073679445730977419253706537166324017962135718579858789922786235345173288376795821169382769178389162592904071632417041015625 * 6861899926539145116497178690909943617026202291368992644795096386077414976682277273179521030781723013884452758666799509001296420059457150268945203200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) = N3.frac (21598495477837942012313914505084516054976460235939105173025728185040534374980332889473693326839043710107616874326752207280599901490937422509284002043576586701) (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1348854239594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((21598495477837942012313914505084516054976460235939105173025728185040534374980332889473693326839043710107616874326752207280599901490937422509284002043576586701 : Int) * 1348854239594 + (1 : Int) * 105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000) * (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 : Int) = (21598495477916284990944807998897605385020103350186885288742072164291161292178848511905591092689796506651032988591587460995628313639400180205913639163576586701 : Int) * 105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 * 1348854239594 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogUp - q11EdgeS004G032082F02LogDown) / q11EdgeS004G032082F02LogDown)) = N3.frac (21598495477916284990944807998897605385020103350186885288742072164291161292178848511905591092689796506651032988591587460995628313639400180205913639163576586701) (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G032082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5159827093198380605178542570313141196396656019877074547355687712187118683638040527683819525099537813174832640794370724541990472115021489948327936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21598495477916284990944807998897605385020103350186885288742072164291161292178848511905591092689796506651032988591587460995628313639400180205913639163576586701 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000) * (5159827093198380605178542570313141196396656019877074547355687712187118683638040527683819525099537813174832640794370724541990472115021489948327936000000000000000000000 : Int) = (15360692444316733804235664674454110737510215333798509731679168034024572550336936870748761760636040663489050410088248676777156971750569767480658731426109384843522970617 : Int) * 105673258868702834794056551840013131702203515287082486729844484345592190640907070006964623874038534413820572483468712438619964868915640114141756129280000000000 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogUp - q11EdgeS004G032082F02LogDown) / q11EdgeS004G032082F02LogDown)) + ((q11EdgeS004G032082F02LogK : Rat) * L2.hi)) = N3.frac (15360692444316733804235664674454110737510215333798509731679168034024572550336936870748761760636040663489050410088248676777156971750569767480658731426109384843522970617) (5159827093198380605178542570313141196396656019877074547355687712187118683638040527683819525099537813174832640794370724541990472115021489948327936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1719942364399460201726180856771047065465552006625691515785229237395706227879346842561273175033179271058277546931456908180663490705007163316109312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3273222076660 : Int) * 1719942364399460201726180856771047065465552006625691515785229237395706227879346842561273175033179271058277546931456908180663490705007163316109312000000000000000000000 ≤ (5120230814770088308854235263253303239702215263123766884736010735046826995867798735490763756074149648451258221031064423272178674181750384499697600683739603799570042541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1582964386395027120434624708163904649789011381784516353425332423932553428579464378897369308220815951533649419501536841401755564445294051336324428582571923180477218816 rfl
  have hInt114 : (5120230814770088308854235263253303239702215263123766884736010735046826995867798735490763756074149648451258221031064423272178674181750384499697600683739603799570042541 : Int) * 1099511627776 < ((3273222076660 : Int)+1) * 1719942364399460201726180856771047065465552006625691515785229237395706227879346842561273175033179271058277546931456908180663490705007163316109312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136977978004433081291556148607142415676540624841175162359896813463152799299882463663903866812363319524628127429920066778907926259713111979784883417428076819522781183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogK : Rat) * L2.lo))) = N3.frac (3273222076660) 1099511627776 := root129_rdn_cert (3273222076660 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5159827093198380605178542570313141196396656019877074547355687712187118683638040527683819525099537813174832640794370724541990472115021489948327936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3273222076663 : Int)-1) * 5159827093198380605178542570313141196396656019877074547355687712187118683638040527683819525099537813174832640794370724541990472115021489948327936000000000000000000000 < (15360692444316733804235664674454110737510215333798509731679168034024572550336936870748761760636040663489050410088248676777156971750569767480658731426109384843522970617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541845192867166439389242716531114238553124420571244837507133619606338848972716491024957908052988173398994107498329667587368644689586638560505963931964473544689057791 rfl
  have hInt118 : (15360692444316733804235664674454110737510215333798509731679168034024572550336936870748761760636040663489050410088248676777156971750569767480658731426109384843522970617 : Int) * 1099511627776 ≤ (3273222076663 : Int) * 5159827093198380605178542570313141196396656019877074547355687712187118683638040527683819525099537813174832640794370724541990472115021489948327936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3617981900331214165789299853782026957843531599305829709848554092580779834665324036658861617046549639775838533296041056954621827425434851387821972068035526455310942208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogUp - q11EdgeS004G032082F02LogDown) / q11EdgeS004G032082F02LogDown)) + ((q11EdgeS004G032082F02LogK : Rat) * L2.hi))) = N3.frac (3273222076663) 1099511627776 := root129_rup_cert (3273222076663 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G032082F02LogPositive.lo = N3.frac (818305519165) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G032082F02LogPositive.hi = N3.frac (3273222076663) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3273222076660 : Int) * 274877906944 = (818305519165 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogK : Rat) * L2.lo))) = q11EdgeS004G032082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3273222076663 : Int) * 1099511627776 = (3273222076663 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082F02LogY * q11EdgeS004G032082F02LogP6) / ((1 : Rat) - (q11EdgeS004G032082F02LogY ^ 2))))) + ((q11EdgeS004G032082F02LogUp - q11EdgeS004G032082F02LogDown) / q11EdgeS004G032082F02LogDown)) + ((q11EdgeS004G032082F02LogK : Rat) * L2.hi))) = q11EdgeS004G032082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G032082F02LogValue : QI := ⟨((818305519165 : Rat) / 274877906944), ((3273222076663 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F02LogValue_exact : logI q11EdgeS004G032082F02LogArgument = q11EdgeS004G032082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082F02LogArgument q11EdgeS004G032082F02LogK q11EdgeS004G032082F02LogPositive q11EdgeS004G032082F02LogValue q11EdgeS004G032082F02LogK_exact q11EdgeS004G032082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F02LogArgument = N3.frac (3210743096427543088921857112441043695350761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (3210743096427543088921857112441043695350761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3210743096427543088921857112441043695350760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F02LogPositive.lo = N3.frac (818305519165) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G032082F02LogPositive.hi = N3.frac (3273222076663) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082F02LogValue.lo = N3.frac (818305519165) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G032082F02LogValue.hi = N3.frac (3273222076663) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (818305519165 : Int) * 274877906944 = (818305519165 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G032082F02LogPositive.lo = q11EdgeS004G032082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3273222076663 : Int) * 1099511627776 = (3273222076663 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082F02LogPositive.hi = q11EdgeS004G032082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082F02AtanMagnitude : Rat := ((1749303934919358017069 : Rat) / 388173723612500000000)
def q11EdgeS004G032082F02AtanReduced : Rat := ((388173723612500000000 : Rat) / 1749303934919358017069)
def q11EdgeS004G032082F02AtanRatio : Rat := ((-196609040469358017069 : Rat) / 7385389463289932068276)
def q11EdgeS004G032082F02AtanDown : Rat := ((-1829405267 : Rat) / 68719476736)
def q11EdgeS004G032082F02AtanUp : Rat := ((-29270484271 : Rat) / 1099511627776)
def q11EdgeS004G032082F02AtanIndex : Nat := 1
theorem q11EdgeS004G032082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082F02AtanArgument = q11EdgeS004G032082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082F02AtanArgument = N3.frac (1749303934919358017069) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (1749303934919358017069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749303934919358017069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082F02AtanMagnitude = N3.frac (1749303934919358017069) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1749303934919358017069 : Int) * 388173723612500000000 = (1749303934919358017069 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082F02AtanArgument = q11EdgeS004G032082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082F02AtanMagnitude = q11EdgeS004G032082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G032082F02AtanMagnitude = N3.frac (1749303934919358017069) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (1749303934919358017069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361130211306858017068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (1749303934919358017069 : Int) = (388173723612500000000 : Int) * 1 * (1749303934919358017069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082F02AtanMagnitude) = N3.frac (388173723612500000000) (1749303934919358017069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082F02AtanReduced = N3.frac (388173723612500000000) (1749303934919358017069) := rfl
  have hInt14 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 1749303934919358017069 = (388173723612500000000 : Int) * 1749303934919358017069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082F02AtanMagnitude) = q11EdgeS004G032082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082F02AtanIndex_exact : atIdx q11EdgeS004G032082F02AtanReduced = q11EdgeS004G032082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G032082F02AtanReduced = N3.frac (388173723612500000000) (1749303934919358017069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1749303934919358017069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749303934919358017068 rfl
  have hInt12 : (1 : Int) * 1749303934919358017069 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1356085853980641982931 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1749303934919358017069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749303934919358017068 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (388173723612500000000 : Int) * 8 < (3 : Int) * 1749303934919358017069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142522015858074051206 rfl
  have hBridge25 : q11EdgeS004G032082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G032082F02AtanIndex]
theorem q11EdgeS004G032082F02AtanRatio_exact : (q11EdgeS004G032082F02AtanReduced - (q11EdgeS004G032082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082F02AtanReduced * ((q11EdgeS004G032082F02AtanIndex : Rat) / 4)) = q11EdgeS004G032082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G032082F02AtanReduced = N3.frac (388173723612500000000) (1749303934919358017069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G032082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G032082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6997215739677432068276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 4 - (1 : Int) * 1749303934919358017069) * (6997215739677432068276 : Int) = (-196609040469358017069 : Int) * 1749303934919358017069 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082F02AtanReduced - ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-196609040469358017069) (6997215739677432068276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (1 : Int) * (1749303934919358017069 : Int) = (97043430903125000000 : Int) * 1749303934919358017069 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082F02AtanReduced * ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (97043430903125000000) (1749303934919358017069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1749303934919358017069 + (97043430903125000000 : Int) * 1) * (1749303934919358017069 : Int) = (1846347365822483017069 : Int) * 1 * 1749303934919358017069 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082F02AtanReduced * ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1846347365822483017069) (1749303934919358017069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6997215739677432068276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1749303934919358017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7385389463289932068276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1846347365822483017069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-196609040469358017069 : Int) * 1749303934919358017069 * (7385389463289932068276 : Int) = (-196609040469358017069 : Int) * 6997215739677432068276 * (1846347365822483017069 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082F02AtanReduced - ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F02AtanReduced * ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-196609040469358017069) (7385389463289932068276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082F02AtanRatio = N3.frac (-196609040469358017069) (7385389463289932068276) := rfl
  have hInt35 : (7385389463289932068276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7385389463289932068276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-196609040469358017069 : Int) * 7385389463289932068276 = (-196609040469358017069 : Int) * 7385389463289932068276 := rfl
  have hBridge38 : ((q11EdgeS004G032082F02AtanReduced - ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F02AtanReduced * ((q11EdgeS004G032082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082F02AtanDown_exact : rdn q11EdgeS004G032082F02AtanRatio = q11EdgeS004G032082F02AtanDown := by
  have hBridge1 : q11EdgeS004G032082F02AtanRatio = N3.frac (-196609040469358017069) (7385389463289932068276) := rfl
  have hInt2 : 0 < (7385389463289932068276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-29270484272 : Int) * 7385389463289932068276 ≤ (-196609040469358017069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5881185583169305646528 rfl
  have hInt4 : (-196609040469358017069 : Int) * 1099511627776 < ((-29270484272 : Int)+1) * 7385389463289932068276 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1504203880120626421747 rfl
  have hBridge5 : (rdn q11EdgeS004G032082F02AtanRatio) = N3.frac (-29270484272) 1099511627776 := root129_rdn_cert (-29270484272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29270484272 : Int) * 68719476736 = (-1829405267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082F02AtanRatio) = q11EdgeS004G032082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082F02AtanUp_exact : rup q11EdgeS004G032082F02AtanRatio = q11EdgeS004G032082F02AtanUp := by
  have hBridge1 : q11EdgeS004G032082F02AtanRatio = N3.frac (-196609040469358017069) (7385389463289932068276) := rfl
  have hInt2 : 0 < (7385389463289932068276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-29270484271 : Int)-1) * 7385389463289932068276 < (-196609040469358017069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5881185583169305646527 rfl
  have hInt4 : (-196609040469358017069 : Int) * 1099511627776 ≤ (-29270484271 : Int) * 7385389463289932068276 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1504203880120626421748 rfl
  have hBridge5 : (rup q11EdgeS004G032082F02AtanRatio) = N3.frac (-29270484271) 1099511627776 := root129_rup_cert (-29270484271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F02AtanUp = N3.frac (-29270484271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29270484271 : Int) * 1099511627776 = (-29270484271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082F02AtanRatio) = q11EdgeS004G032082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082F02AtanH0 : Rat := ((8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS004G032082F02AtanH1 : Rat := ((574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS004G032082F02AtanH2 : Rat := ((72944494435046120767780622345519382965406948414322914686701407294493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS004G032082F02AtanH3 : Rat := ((2206557537216089415934094929234938227255247919 : Rat) / (693 * 2 ^ 144))
def q11EdgeS004G032082F02AtanH4 : Rat := ((51915910798887751279055 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G032082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F02AtanP1 : Rat := ((3346723630927341289 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G032082F02AtanP2 : Rat := ((11200559061807486910801880006284181521 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G032082F02AtanP3 : Rat := ((37485175691748487833193539647169462220190942221994120569 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G032082F02AtanP4 : Rat := ((125452523297037811392493826871558415869584023743021099215609897388877873441 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G032082F02AtanP5 : Rat := ((419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G032082F02AtanP6 : Rat := ((1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G032082F02AtanH6_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 6 0 = q11EdgeS004G032082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082F02AtanH5_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 5 1 = q11EdgeS004G032082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3346723630927341289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH6)) = q11EdgeS004G032082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F02AtanDown ^ 2) 5 0 q11EdgeS004G032082F02AtanH6 q11EdgeS004G032082F02AtanH5 q11EdgeS004G032082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1c168604db261f5 : q11EdgeS004G032082F02AtanH4 = N3.frac (51915910798887751279055) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanH4_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 4 2 = q11EdgeS004G032082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH4 = N3.frac (51915910798887751279055) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f1c168604db261f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3346723630927341289 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-3346723630927341289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH5) = N3.frac (-3346723630927341289) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-3346723630927341289 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51915910798887751279055 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH5)) = N3.frac (51915910798887751279055) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51915910798887751279055 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51915910798887751279055 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH5)) = q11EdgeS004G032082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F02AtanDown ^ 2) 4 1 q11EdgeS004G032082F02AtanH5 q11EdgeS004G032082F02AtanH4 q11EdgeS004G032082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bed014161634a4d0 : q11EdgeS004G032082F02AtanH3 = N3.frac (2206557537216089415934094929234938227255247919) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanH3_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 3 3 = q11EdgeS004G032082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH3 = N3.frac (2206557537216089415934094929234938227255247919) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bed014161634a4d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F02AtanH4 = N3.frac (51915910798887751279055) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f1c168604db261f5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3346723630927341289 : Int) * (51915910798887751279055 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-173748205491753582563025679607080262401895 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH4) = N3.frac (-173748205491753582563025679607080262401895) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-173748205491753582563025679607080262401895 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2206557537216089415934094929234938227255247919 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH4)) = N3.frac (2206557537216089415934094929234938227255247919) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2206557537216089415934094929234938227255247919 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2206557537216089415934094929234938227255247919 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH4)) = q11EdgeS004G032082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F02AtanDown ^ 2) 3 2 q11EdgeS004G032082F02AtanH4 q11EdgeS004G032082F02AtanH3 q11EdgeS004G032082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a62a5554775743f2 : q11EdgeS004G032082F02AtanH2 = N3.frac (72944494435046120767780622345519382965406948414322914686701407294493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanH2_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 2 4 = q11EdgeS004G032082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH2 = N3.frac (72944494435046120767780622345519382965406948414322914686701407294493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a62a5554775743f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F02AtanH3 = N3.frac (2206557537216089415934094929234938227255247919) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bed014161634a4d0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3346723630927341289 : Int) * (2206557537216089415934094929234938227255247919 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-7384738252801922775314167852845326317470539651523882507220027591 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH3) = N3.frac (-7384738252801922775314167852845326317470539651523882507220027591) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-7384738252801922775314167852845326317470539651523882507220027591 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72944494435046120767780622345519382965406948414322914686701407294493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH3)) = N3.frac (72944494435046120767780622345519382965406948414322914686701407294493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72944494435046120767780622345519382965406948414322914686701407294493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72944494435046120767780622345519382965406948414322914686701407294493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH3)) = q11EdgeS004G032082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F02AtanDown ^ 2) 2 3 q11EdgeS004G032082F02AtanH3 q11EdgeS004G032082F02AtanH2 q11EdgeS004G032082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_690074966eb89b8d : q11EdgeS004G032082F02AtanH1 = N3.frac (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanH1_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 1 5 = q11EdgeS004G032082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH1 = N3.frac (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_690074966eb89b8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F02AtanH2 = N3.frac (72944494435046120767780622345519382965406948414322914686701407294493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a62a5554775743f2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3346723630927341289 : Int) * (72944494435046120767780622345519382965406948414322914686701407294493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-244125063271816794008214147867099095588463054798030650984552364314536806168179141221477 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH2) = N3.frac (-244125063271816794008214147867099095588463054798030650984552364314536806168179141221477) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-244125063271816794008214147867099095588463054798030650984552364314536806168179141221477 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH2)) = N3.frac (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH2)) = q11EdgeS004G032082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F02AtanDown ^ 2) 1 4 q11EdgeS004G032082F02AtanH2 q11EdgeS004G032082F02AtanH1 q11EdgeS004G032082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3d73c1a2b46eed4 : q11EdgeS004G032082F02AtanH0 = N3.frac (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanH0_exact : hsum (-q11EdgeS004G032082F02AtanDown ^ 2) 0 6 = q11EdgeS004G032082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge8 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (-3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F02AtanH0 = N3.frac (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a3d73c1a2b46eed4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F02AtanH1 = N3.frac (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_690074966eb89b8d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3346723630927341289 : Int) * (574164212990031754895458282461710971220438391116138582992751340947284682243307869599458203 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-1921568939646538409930845005329509021517460247704566310819283133717595736571253314834929934595642373671643667 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH1) = N3.frac (-1921568939646538409930845005329509021517460247704566310819283133717595736571253314834929934595642373671643667) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-1921568939646538409930845005329509021517460247704566310819283133717595736571253314834929934595642373671643667 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH1)) = N3.frac (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F02AtanDown ^ 2)) * q11EdgeS004G032082F02AtanH1)) = q11EdgeS004G032082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F02AtanDown ^ 2) 0 5 q11EdgeS004G032082F02AtanH1 q11EdgeS004G032082F02AtanH0 q11EdgeS004G032082F02AtanH1_exact hBridge33
theorem q11EdgeS004G032082F02AtanP0_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81fff21d01ce64c1 : q11EdgeS004G032082F02AtanP1 = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanP1_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP1 = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_81fff21d01ce64c1
  have hBridge2 : q11EdgeS004G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge10 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3346723630927341289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02AtanP0 * (q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3346723630927341289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (3346723630927341289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F02AtanP0 * (q11EdgeS004G032082F02AtanDown ^ 2)) = q11EdgeS004G032082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02AtanDown ^ 2) 0 q11EdgeS004G032082F02AtanP0 q11EdgeS004G032082F02AtanP1 q11EdgeS004G032082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_55b506202f3468df : q11EdgeS004G032082F02AtanP2 = N3.frac (11200559061807486910801880006284181521) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanP2_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP2 = N3.frac (11200559061807486910801880006284181521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_55b506202f3468df
  have hBridge2 : q11EdgeS004G032082F02AtanP1 = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_81fff21d01ce64c1
  have hBridge3 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge10 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3346723630927341289 : Int) * (3346723630927341289 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (11200559061807486910801880006284181521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02AtanP1 * (q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (11200559061807486910801880006284181521) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11200559061807486910801880006284181521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (11200559061807486910801880006284181521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F02AtanP1 * (q11EdgeS004G032082F02AtanDown ^ 2)) = q11EdgeS004G032082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02AtanDown ^ 2) 1 q11EdgeS004G032082F02AtanP1 q11EdgeS004G032082F02AtanP2 q11EdgeS004G032082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d04b08c6ce896972 : q11EdgeS004G032082F02AtanP3 = N3.frac (37485175691748487833193539647169462220190942221994120569) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanP3_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP3 = N3.frac (37485175691748487833193539647169462220190942221994120569) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d04b08c6ce896972
  have hBridge2 : q11EdgeS004G032082F02AtanP2 = N3.frac (11200559061807486910801880006284181521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_55b506202f3468df
  have hBridge3 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge10 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11200559061807486910801880006284181521 : Int) * (3346723630927341289 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (37485175691748487833193539647169462220190942221994120569 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02AtanP2 * (q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (37485175691748487833193539647169462220190942221994120569) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37485175691748487833193539647169462220190942221994120569 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (37485175691748487833193539647169462220190942221994120569 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F02AtanP2 * (q11EdgeS004G032082F02AtanDown ^ 2)) = q11EdgeS004G032082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02AtanDown ^ 2) 2 q11EdgeS004G032082F02AtanP2 q11EdgeS004G032082F02AtanP3 q11EdgeS004G032082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdb438bd1496389b : q11EdgeS004G032082F02AtanP4 = N3.frac (125452523297037811392493826871558415869584023743021099215609897388877873441) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanP4_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP4 = N3.frac (125452523297037811392493826871558415869584023743021099215609897388877873441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fdb438bd1496389b
  have hBridge2 : q11EdgeS004G032082F02AtanP3 = N3.frac (37485175691748487833193539647169462220190942221994120569) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d04b08c6ce896972
  have hBridge3 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge10 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37485175691748487833193539647169462220190942221994120569 : Int) * (3346723630927341289 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (125452523297037811392493826871558415869584023743021099215609897388877873441 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02AtanP3 * (q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (125452523297037811392493826871558415869584023743021099215609897388877873441) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125452523297037811392493826871558415869584023743021099215609897388877873441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (125452523297037811392493826871558415869584023743021099215609897388877873441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F02AtanP3 * (q11EdgeS004G032082F02AtanDown ^ 2)) = q11EdgeS004G032082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02AtanDown ^ 2) 3 q11EdgeS004G032082F02AtanP3 q11EdgeS004G032082F02AtanP4 q11EdgeS004G032082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eaa2f970fd8c419f : q11EdgeS004G032082F02AtanP5 = N3.frac (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanP5_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP5 = N3.frac (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_eaa2f970fd8c419f
  have hBridge2 : q11EdgeS004G032082F02AtanP4 = N3.frac (125452523297037811392493826871558415869584023743021099215609897388877873441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fdb438bd1496389b
  have hBridge3 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge10 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125452523297037811392493826871558415869584023743021099215609897388877873441 : Int) * (3346723630927341289 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02AtanP4 * (q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F02AtanP4 * (q11EdgeS004G032082F02AtanDown ^ 2)) = q11EdgeS004G032082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02AtanDown ^ 2) 4 q11EdgeS004G032082F02AtanP4 q11EdgeS004G032082F02AtanP5 q11EdgeS004G032082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4edd8323b8a1f1cd : q11EdgeS004G032082F02AtanP6 = N3.frac (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanP6_exact : (q11EdgeS004G032082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G032082F02AtanP6 = N3.frac (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_4edd8323b8a1f1cd
  have hBridge2 : q11EdgeS004G032082F02AtanP5 = N3.frac (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_eaa2f970fd8c419f
  have hBridge3 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1829405267 : Int) * (-1829405267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3346723630927341289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F02AtanDown ^ 2) = (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanDown) := pow_two q11EdgeS004G032082F02AtanDown
  have hBridge10 : (q11EdgeS004G032082F02AtanDown ^ 2) = N3.frac (3346723630927341289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419854924277659257053319868918627635651717669342547864805115899354033449394903852250355805449 : Int) * (3346723630927341289 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F02AtanP5 * (q11EdgeS004G032082F02AtanDown ^ 2)) = N3.frac (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F02AtanP5 * (q11EdgeS004G032082F02AtanDown ^ 2)) = q11EdgeS004G032082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F02AtanDown ^ 2) 5 q11EdgeS004G032082F02AtanP5 q11EdgeS004G032082F02AtanP6 q11EdgeS004G032082F02AtanP5_exact hBridge19
def q11EdgeS004G032082F02AtanSeries : QI := ⟨((-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123 : Rat) / (45045 * 2 ^ 468)), ((-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS004G032082F02AtanShifted : QI := ⟨((714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869 : Rat) / (4295825958251953125 * 2 ^ 468)), ((714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G032082F02AtanPositive : QI := ⟨((4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G032082F02AtanValue : QI := ⟨((1487015510095 : Rat) / 1099511627776), ((1487015510097 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6fe460a37c67688a : q11EdgeS004G032082F02AtanSeries.lo = N3.frac (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4dd623330359ffc : q11EdgeS004G032082F02AtanSeries.hi = N3.frac (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanSeries_exact : atser q11EdgeS004G032082F02AtanRatio = q11EdgeS004G032082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082F02AtanRatio q11EdgeS004G032082F02AtanDown q11EdgeS004G032082F02AtanUp q11EdgeS004G032082F02AtanH0 q11EdgeS004G032082F02AtanP6 q11EdgeS004G032082F02AtanSeries
    q11EdgeS004G032082F02AtanDown_exact q11EdgeS004G032082F02AtanUp_exact q11EdgeS004G032082F02AtanH0_exact q11EdgeS004G032082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F02AtanDown = N3.frac (-1829405267) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G032082F02AtanUp = N3.frac (-29270484271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082F02AtanH0 = N3.frac (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a3d73c1a2b46eed4
  have hBridge7 : q11EdgeS004G032082F02AtanP6 = N3.frac (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_4edd8323b8a1f1cd
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1829405267 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1829405266 rfl
  have hBridge11 : q11EdgeS004G032082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1829405267 : Int) * (8135778480371685596227119422869723290835222571719623785689943933225386676285547003286882099468627913631983048173 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-14883636003137217747405927600435872043086529001821165000799662660377218683708403683789088424775925806461570887982400927191 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanH0) = N3.frac (-14883636003137217747405927600435872043086529001821165000799662660377218683708403683789088424775925806461570887982400927191) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082F02AtanDown) = N3.frac (1829405267) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1829405267) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1829405267 : Int) * (1405138396641251723341231704597081644378945161833517722101520844749419392801697570215280858380761563203708883761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) = N3.frac (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) / (13 : Rat)) = N3.frac (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-14883636003137217747405927600435872043086529001821165000799662660377218683708403683789088424775925806461570887982400927191 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanH0) - (((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) / (13 : Rat))) = N3.frac (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-14883636003137217747405927600435872043086529001821165000799662660377218683708403683789088424775925806461570887982400927191 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (2570567583679441012153276118657289273055863222962404697950364542094877132383367421492937126206046295196018425887064169187 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-913717789457812647735984503358570647890749855033331174154142917741824800957065368880431525104157107324960111075266598647415304635091477169870213 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanH0) + (((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) / (13 : Rat))) = N3.frac (-913717789457812647735984503358570647890749855033331174154142917741824800957065368880431525104157107324960111075266598647415304635091477169870213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29270484271 : Int) * 68719476736 - (-1829405267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G032082F02AtanUp - q11EdgeS004G032082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-913717789457812647735984503358570647890749855033331174154142917741824800957065368880431525104157107324960111075266598647415304635091477169870213 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanH0) + (((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F02AtanUp - q11EdgeS004G032082F02AtanDown)) = N3.frac (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082F02AtanSeries.lo = N3.frac (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6fe460a37c67688a
  have hBridge53 : q11EdgeS004G032082F02AtanSeries.hi = N3.frac (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4dd623330359ffc
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanH0) - (((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) / (13 : Rat))) = q11EdgeS004G032082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082F02AtanDown * q11EdgeS004G032082F02AtanH0) + (((-q11EdgeS004G032082F02AtanDown) * q11EdgeS004G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F02AtanUp - q11EdgeS004G032082F02AtanDown)) = q11EdgeS004G032082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7badc484f27f5e96 : q11EdgeS004G032082F02AtanShifted.lo = N3.frac (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86397d091fbee80f : q11EdgeS004G032082F02AtanShifted.hi = N3.frac (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanShifted_exact : atanS q11EdgeS004G032082F02AtanReduced = q11EdgeS004G032082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082F02AtanReduced q11EdgeS004G032082F02AtanRatio q11EdgeS004G032082F02AtanIndex q11EdgeS004G032082F02AtanSeries q11EdgeS004G032082F02AtanShifted
    q11EdgeS004G032082F02AtanIndex_exact q11EdgeS004G032082F02AtanRatio_exact q11EdgeS004G032082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082F02AtanSeries.lo = N3.frac (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6fe460a37c67688a
  have hBridge9 : q11EdgeS004G032082F02AtanSeries.hi = N3.frac (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4dd623330359ffc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-913717789457812647753798536713469174104972058535626188816420049876954265513861395157149023631573843555906165359874499473123712326488831862336123 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G032082F02AtanSeries.lo) = N3.frac (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-913717789426588921143066477021143231159568553678007597139067003334686237779868964677905423556698195544219869251417351872976198661832441935074693 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G032082F02AtanSeries.hi) = N3.frac (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082F02AtanShifted.lo = N3.frac (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7badc484f27f5e96
  have hBridge21 : q11EdgeS004G032082F02AtanShifted.hi = N3.frac (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86397d091fbee80f
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G032082F02AtanSeries.lo) = q11EdgeS004G032082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G032082F02AtanSeries.hi) = q11EdgeS004G032082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8fafe9a7292c2747 : q11EdgeS004G032082F02AtanPositive.lo = N3.frac (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19b0506ab046aaae : q11EdgeS004G032082F02AtanPositive.hi = N3.frac (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F02AtanPositive_exact : atanP q11EdgeS004G032082F02AtanMagnitude = q11EdgeS004G032082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082F02AtanMagnitude q11EdgeS004G032082F02AtanReduced q11EdgeS004G032082F02AtanShifted q11EdgeS004G032082F02AtanPositive
    q11EdgeS004G032082F02AtanReduced_exact q11EdgeS004G032082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F02AtanMagnitude = N3.frac (1749303934919358017069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (1749303934919358017069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361130211306858017068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082F02AtanShifted.lo = N3.frac (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7badc484f27f5e96
  have hBridge24 : q11EdgeS004G032082F02AtanShifted.hi = N3.frac (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86397d091fbee80f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (714932256523956549519355436728636794712762891203658994934802548359818632076756878424128554138963414277161162335832766349365447941026594080610986321948665328523 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F02AtanShifted.hi) = N3.frac (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (714932256520978822899692793239261670902052020302329735919291542119322753512112868484369713054252082892613515114697081402534294603295565737090073854238292298869 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F02AtanShifted.lo) = N3.frac (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082F02AtanPositive.lo = N3.frac (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fafe9a7292c2747
  have hBridge46 : q11EdgeS004G032082F02AtanPositive.hi = N3.frac (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_19b0506ab046aaae
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F02AtanShifted.hi) = q11EdgeS004G032082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F02AtanShifted.lo) = q11EdgeS004G032082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082F02AtanValue_exact : atanI q11EdgeS004G032082F02AtanArgument = q11EdgeS004G032082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082F02AtanArgument q11EdgeS004G032082F02AtanMagnitude q11EdgeS004G032082F02AtanPositive q11EdgeS004G032082F02AtanValue
    q11EdgeS004G032082F02AtanMagnitude_exact q11EdgeS004G032082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F02AtanArgument = N3.frac (1749303934919358017069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (1749303934919358017069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749303934919358017069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F02AtanPositive.lo = N3.frac (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fafe9a7292c2747
  have hBridge10 : q11EdgeS004G032082F02AtanPositive.hi = N3.frac (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_19b0506ab046aaae
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1487015510095 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2050183087530752912794574011905927029172370763964045476317073352606810547322493017497184286067165775195067232398222924375454333043718873801890885855520449626112 rfl
  have hInt13 : (4427925655999600164243255628440812849112872055429021351163858497018327197385156818322939048971015658648284308084814652671584086679348836692199395292156524088437 : Int) * 1099511627776 < ((1487015510095 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1223861946058808325684855080725589395823606745251978726220899249602379125984307928125643301872982205873387546177203074126152279992375844150109114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS004G032082F02AtanPositive.lo) = N3.frac (1487015510095) 1099511627776 := root129_rdn_cert (1487015510095 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1487015510097 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2050183114597643786767091229481414416247765676061488204762402383206275516377442490630069997688013320467871908708302071652507622480353646571549399298154352869375 rfl
  have hInt17 : (4427925656002577890879288497098135779115980071793508192304349390804903196962490691273743838422260994760946093245651077523757513909956995028228340825047370707851 : Int) * 1099511627776 ≤ (1487015510097 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1223861918991917451712337863150102008748211833154535997775570219002914156929358454992757590252134660600582869867123926849098990555741071380450600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS004G032082F02AtanPositive.hi) = N3.frac (1487015510097) 1099511627776 := root129_rup_cert (1487015510097 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082F02AtanValue.lo = N3.frac (1487015510095) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082F02AtanValue.hi = N3.frac (1487015510097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1487015510095 : Int) * 1099511627776 = (1487015510095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082F02AtanPositive.lo) = q11EdgeS004G032082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1487015510097 : Int) * 1099511627776 = (1487015510097 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082F02AtanPositive.hi) = q11EdgeS004G032082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082F02 : EV := ⟨⟨((1875122634717 : Rat) / 549755813888), ((937561317361 : Rat) / 274877906944)⟩, ⟨((818305519165 : Rat) / 549755813888), ((3273222076663 : Rat) / 2199023255552)⟩, ⟨((1487015510095 : Rat) / 1099511627776), ((1487015510097 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082F02AtU_exact : edge q11EdgeS004G032082F02U q11EdgeS004G032082Y = q11EdgeS004G032082F02 := by
  refine q11Edge082_exact q11EdgeS004G032082F02U q11EdgeS004G032082Y q11EdgeS004G032082F02LogArgument q11EdgeS004G032082F02AtanArgument q11EdgeS004G032082F02LogValue q11EdgeS004G032082F02AtanValue q11EdgeS004G032082F02
    q11EdgeS004G032082F02LogArgument_exact q11EdgeS004G032082F02AtanArgument_exact q11EdgeS004G032082F02LogValue_exact q11EdgeS004G032082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F02U = N3.frac (1749303934919358017069) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (1749303934919358017069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749303934919358017069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082F02LogValue.lo = N3.frac (818305519165) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G032082F02LogValue.hi = N3.frac (3273222076663) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (818305519165 : Int) * (549755813888 : Int) = (818305519165 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) = N3.frac (818305519165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3273222076663 : Int) * (2199023255552 : Int) = (3273222076663 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) = N3.frac (3273222076663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082F02AtanValue.lo = N3.frac (1487015510095) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082F02AtanValue.hi = N3.frac (1487015510097) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((818305519165 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (268549705277 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) - (1 : Rat)) = N3.frac (268549705277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (222346358379831751774715248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1749303934919358017069 : Int) * (268549705277 : Int) * (222346358379831751774715248640000 : Int) = (469775056162489984245927085373113 : Int) * 404445669809923405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) - (1 : Rat))) = N3.frac (469775056162489984245927085373113) (222346358379831751774715248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1487015510095 : Int) * (2779329479747896897183940608 : Int) = (3607627172644482710113671875 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.lo) = N3.frac (3607627172644482710113671875) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (222346358379831751774715248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (222346358379831751774715248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((469775056162489984245927085373113 : Int) * 2779329479747896897183940608 + (3607627172644482710113671875 : Int) * 222346358379831751774715248640000) * (222346358379831751774715248640000 : Int) = (758385229974048601055020835373113 : Int) * 222346358379831751774715248640000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.lo)) = N3.frac (758385229974048601055020835373113) (222346358379831751774715248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3273222076663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1074198821111 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) - (1 : Rat)) = N3.frac (1074198821111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1749303934919358017069 : Int) * (1074198821111 : Int) * (889385433519327007098860994560000 : Int) = (1879100224655207848788466415543659 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) - (1 : Rat))) = N3.frac (1879100224655207848788466415543659) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1487015510097 : Int) * (2779329479747896897183940608 : Int) = (3607627172649334881658828125 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.hi) = N3.frac (3607627172649334881658828125) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1879100224655207848788466415543659 : Int) * 2779329479747896897183940608 + (3607627172649334881658828125 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (3033540919902995010919291415543659 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.hi)) = N3.frac (3033540919902995010919291415543659) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (222346358379831751774715248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3750245269434 : Int) * 222346358379831751774715248640000 ≤ (758385229974048601055020835373113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201431936986394334141692864626688 rfl
  have hInt80 : (758385229974048601055020835373113 : Int) * 1099511627776 < ((3750245269434 : Int)+1) * 222346358379831751774715248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20914421393437417633022384013311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.lo))) = N3.frac (3750245269434) 1099511627776 := root129_rdn_cert (3750245269434 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3750245269444 : Int)-1) * 889385433519327007098860994560000 < (3033540919902995010919291415543659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278604987982274182841577854992383 rfl
  have hInt84 : (3033540919902995010919291415543659 : Int) * 1099511627776 ≤ (3750245269444 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610780445537052824257283139567616 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.hi))) = N3.frac (3750245269444) 1099511627776 := root129_rup_cert (3750245269444 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082F02.g.lo = N3.frac (1875122634717) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3750245269434 : Int) * 549755813888 = (1875122634717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.lo))) = q11EdgeS004G032082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082F02.g.hi = N3.frac (937561317361) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3750245269444 : Int) * 274877906944 = (937561317361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F02AtanValue.hi))) = q11EdgeS004G032082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082F02.l.lo = N3.frac (818305519165) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818305519165 : Int) * 549755813888 = (818305519165 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.lo) = q11EdgeS004G032082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082F02.l.hi = N3.frac (3273222076663) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3273222076663 : Int) * 2199023255552 = (3273222076663 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F02LogValue.hi) = q11EdgeS004G032082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082F02.a.lo = N3.frac (1487015510095) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1487015510095 : Int) * 1099511627776 = (1487015510095 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082F02AtanValue.lo = q11EdgeS004G032082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082F02.a.hi = N3.frac (1487015510097) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1487015510097 : Int) * 1099511627776 = (1487015510097 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082F02AtanValue.hi = q11EdgeS004G032082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082F02_exact : edge (q11EdgeS004G032082X + frequencyEdge 2) q11EdgeS004G032082Y = q11EdgeS004G032082F02 := by
  rw [q11EdgeS004G032082F02U_exact]
  exact q11EdgeS004G032082F02AtU_exact

end Li2Lean.P0.Q11Data
end
