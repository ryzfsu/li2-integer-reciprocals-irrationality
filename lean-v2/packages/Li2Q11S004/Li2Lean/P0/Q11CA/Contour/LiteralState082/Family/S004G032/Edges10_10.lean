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
def q11EdgeS004G032082F01U : Rat := ((1344858265109434612069 : Rat) / 404445669809923405000)
def q11EdgeS004G032082F01LogArgument : Rat := ((1959322592936351850098258984888692520460761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082F01AtanArgument : Rat := ((1344858265109434612069 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082F01U_exact : q11EdgeS004G032082X + frequencyEdge 1 = q11EdgeS004G032082F01U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 2 + (3 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (1344858265109434612069 : Int) * 404445669809923405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G032082X + frequencyEdge 1) = N3.frac (1344858265109434612069) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082F01U = N3.frac (1344858265109434612069) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1344858265109434612069 : Int) * 404445669809923405000 = (1344858265109434612069 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X + frequencyEdge 1) = q11EdgeS004G032082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082F01LogArgument_exact : q11EdgeS004G032082F01U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082F01LogArgument := by
  have hBridge1 : q11EdgeS004G032082F01U = N3.frac (1344858265109434612069) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1344858265109434612069 : Int) * (1344858265109434612069 : Int) * (163576299827997588403941811966794025000000 : Int) = (1808643753233158310048102734888692520460761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082F01U * q11EdgeS004G032082F01U) = N3.frac (1808643753233158310048102734888692520460761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01U ^ 2) = (q11EdgeS004G032082F01U * q11EdgeS004G032082F01U) := pow_two q11EdgeS004G032082F01U
  have hBridge8 : (q11EdgeS004G032082F01U ^ 2) = N3.frac (1808643753233158310048102734888692520460761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1808643753233158310048102734888692520460761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (1959322592936351850098258984888692520460761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082F01U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (1959322592936351850098258984888692520460761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082F01LogArgument = N3.frac (1959322592936351850098258984888692520460761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1959322592936351850098258984888692520460761 : Int) * 163576299827997588403941811966794025000000 = (1959322592936351850098258984888692520460761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082F01U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082F01AtanArgument_exact : q11EdgeS004G032082F01U / q11EdgeS004G032082Y = q11EdgeS004G032082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G032082F01U = N3.frac (1344858265109434612069) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1344858265109434612069 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (1344858265109434612069 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082F01U / q11EdgeS004G032082Y) = N3.frac (1344858265109434612069) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082F01AtanArgument = N3.frac (1344858265109434612069) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344858265109434612069 : Int) * 388173723612500000000 = (1344858265109434612069 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082F01U / q11EdgeS004G032082Y) = q11EdgeS004G032082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082F01LogK : Int := 4
def q11EdgeS004G032082F01LogDown : Rat := ((411562137929 : Rat) / 549755813888)
def q11EdgeS004G032082F01LogUp : Rat := ((823124275859 : Rat) / 1099511627776)
def q11EdgeS004G032082F01LogY : Rat := ((-138193675959 : Rat) / 961317951817)
theorem q11EdgeS004G032082F01LogK_exact : logRed q11EdgeS004G032082F01LogArgument = q11EdgeS004G032082F01LogK := by
  have hBridge1 : q11EdgeS004G032082F01LogArgument = N3.frac (1959322592936351850098258984888692520460761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-72707935315999967452035309905681857499159 : Int) * 1959322592936351850098258984888692520460761 + (870898171068731782834168949227648263080714 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082F01LogArgument.num = (1959322592936351850098258984888692520460761 : Int) ∧ q11EdgeS004G032082F01LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-72707935315999967452035309905681857499159) (870898171068731782834168949227648263080714) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1959322592936351850098258984888692520460761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1959322592936351850098258984888692520460761 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1959322592936351850098258984888692520460761 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2617220797247961414463068991468704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1959322592936351850098258984888692520460761 : Int) * 1 * (2617220797247961414463068991468704400000000 : Int) = (1959322592936351850098258984888692520460761 : Int) * 163576299827997588403941811966794025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082F01LogArgument / pow2z (4 : Int)) = N3.frac (1959322592936351850098258984888692520460761) (2617220797247961414463068991468704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2617220797247961414463068991468704400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2617220797247961414463068991468704399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1959322592936351850098258984888692520460761 : Int) * 3 ≤ (4 : Int) * 2617220797247961414463068991468704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4590915410182790107557499011208740038617717 rfl
  have hBridge42 : (q11EdgeS004G032082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2617220797247961414463068991468704400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2617220797247961414463068991468704399999999 rfl
  have hInt45 : (2 : Int) * 2617220797247961414463068991468704400000000 ≤ (1959322592936351850098258984888692520460761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643526184313132721368638971728668761382283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G032082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1959322592936351850098258984888692520460761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G032082F01LogDown_exact : rdn (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK) = q11EdgeS004G032082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogArgument = N3.frac (1959322592936351850098258984888692520460761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2617220797247961414463068991468704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1959322592936351850098258984888692520460761 : Int) * 1 * (2617220797247961414463068991468704400000000 : Int) = (1959322592936351850098258984888692520460761 : Int) * 163576299827997588403941811966794025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK) = N3.frac (1959322592936351850098258984888692520460761) (2617220797247961414463068991468704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2617220797247961414463068991468704400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823124275858 : Int) * 2617220797247961414463068991468704400000000 ≤ (1959322592936351850098258984888692520460761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515583717966810531612010228709137445697536 rfl
  have hInt18 : (1959322592936351850098258984888692520460761 : Int) * 1099511627776 < ((823124275858 : Int)+1) * 2617220797247961414463068991468704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101637079281150882851058762759566954302463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK)) = N3.frac (823124275858) 1099511627776 := root129_rdn_cert (823124275858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F01LogDown = N3.frac (411562137929) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823124275858 : Int) * 549755813888 = (411562137929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK)) = q11EdgeS004G032082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F01LogUp_exact : rup (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK) = q11EdgeS004G032082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogArgument = N3.frac (1959322592936351850098258984888692520460761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2617220797247961414463068991468704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1959322592936351850098258984888692520460761 : Int) * 1 * (2617220797247961414463068991468704400000000 : Int) = (1959322592936351850098258984888692520460761 : Int) * 163576299827997588403941811966794025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK) = N3.frac (1959322592936351850098258984888692520460761) (2617220797247961414463068991468704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2617220797247961414463068991468704400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823124275859 : Int)-1) * 2617220797247961414463068991468704400000000 < (1959322592936351850098258984888692520460761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515583717966810531612010228709137445697535 rfl
  have hInt18 : (1959322592936351850098258984888692520460761 : Int) * 1099511627776 ≤ (823124275859 : Int) * 2617220797247961414463068991468704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101637079281150882851058762759566954302464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK)) = N3.frac (823124275859) 1099511627776 := root129_rup_cert (823124275859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082F01LogUp = N3.frac (823124275859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823124275859 : Int) * 1099511627776 = (823124275859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082F01LogArgument / pow2z q11EdgeS004G032082F01LogK)) = q11EdgeS004G032082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082F01LogY_exact : logCoordinate q11EdgeS004G032082F01LogDown = q11EdgeS004G032082F01LogY := by
  have hBridge1 : q11EdgeS004G032082F01LogDown = N3.frac (411562137929) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411562137929 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138193675959 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082F01LogDown - (1 : Rat)) = N3.frac (-138193675959) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411562137929 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961317951817 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082F01LogDown + (1 : Rat)) = N3.frac (961317951817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138193675959 : Int) * 549755813888 * (961317951817 : Int) = (-138193675959 : Int) * 549755813888 * (961317951817 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082F01LogDown - (1 : Rat)) / (q11EdgeS004G032082F01LogDown + (1 : Rat))) = N3.frac (-138193675959) (961317951817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082F01LogDown = ((q11EdgeS004G032082F01LogDown - (1 : Rat)) / (q11EdgeS004G032082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082F01LogDown = N3.frac (-138193675959) (961317951817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt23 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138193675959 : Int) * 961317951817 = (-138193675959 : Int) * 961317951817 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082F01LogDown = q11EdgeS004G032082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082F01LogH0 : Rat := ((261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628 : Rat) / 259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865)
def q11EdgeS004G032082F01LogH1 : Rat := ((284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369 : Rat) / 842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355)
def q11EdgeS004G032082F01LogH2 : Rat := ((61682224582523955901333053235348162135506941347175211511824211065127726688 : Rat) / 303852661228336787276517581670954740353940680575425263846651149187265870065)
def q11EdgeS004G032082F01LogH3 : Rat := ((9547770285996381139426203585708586009319586595735 : Rat) / 65759565515295485256476110706651542606086252318317)
def q11EdgeS004G032082F01LogH4 : Rat := ((10337331678017501120743508 : Rat) / 91489088244077561426547411)
def q11EdgeS004G032082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F01LogP1 : Rat := ((19097492075061094569681 : Rat) / 924132204485631933601489)
def q11EdgeS004G032082F01LogP2 : Rat := ((364714203557021311745620598102594506564441761 : Rat) / 854020331367473834499689749437033020858263017121)
def q11EdgeS004G032082F01LogP3 : Rat := ((6965126612092433368990958644808303467430329863964733174084280848241 : Rat) / 789227691502173473445500212132349974945300469027078607393899088798093169)
def q11EdgeS004G032082F01LogP4 : Rat := ((133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121 : Rat) / 729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641)
def q11EdgeS004G032082F01LogP5 : Rat := ((2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401 : Rat) / 674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449)
def q11EdgeS004G032082F01LogP6 : Rat := ((48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081 : Rat) / 622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561)
theorem q11EdgeS004G032082F01LogH6_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 6 0 = q11EdgeS004G032082F01LogH6 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082F01LogH5_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 5 1 = q11EdgeS004G032082F01LogH5 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19097492075061094569681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 924132204485631933601489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH6)) = q11EdgeS004G032082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 5 0 q11EdgeS004G032082F01LogH6 q11EdgeS004G032082F01LogH5 q11EdgeS004G032082F01LogH6_exact hBridge32
theorem q11EdgeS004G032082F01LogH4_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 4 2 = q11EdgeS004G032082F01LogH4 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH4 = N3.frac (10337331678017501120743508) (91489088244077561426547411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10165454249341951269616379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19097492075061094569681 : Int) * (1 : Int) * (10165454249341951269616379 : Int) = (19097492075061094569681 : Int) * 924132204485631933601489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH5) = N3.frac (19097492075061094569681) (10165454249341951269616379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10165454249341951269616379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91489088244077561426547411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10165454249341951269616379 + (19097492075061094569681 : Int) * 9) * (91489088244077561426547411 : Int) = (10337331678017501120743508 : Int) * 9 * 10165454249341951269616379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH5)) = N3.frac (10337331678017501120743508) (91489088244077561426547411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91489088244077561426547411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91489088244077561426547411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10337331678017501120743508 : Int) * 91489088244077561426547411 = (10337331678017501120743508 : Int) * 91489088244077561426547411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH5)) = q11EdgeS004G032082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 4 1 q11EdgeS004G032082F01LogH5 q11EdgeS004G032082F01LogH4 q11EdgeS004G032082F01LogH5_exact hBridge32
theorem q11EdgeS004G032082F01LogH3_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 3 3 = q11EdgeS004G032082F01LogH3 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH3 = N3.frac (9547770285996381139426203585708586009319586595735) (65759565515295485256476110706651542606086252318317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F01LogH4 = N3.frac (10337331678017501120743508) (91489088244077561426547411) := rfl
  have hInt19 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91489088244077561426547411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9394223645042212179496587243807363229440893188331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19097492075061094569681 : Int) * (10337331678017501120743508 : Int) * (9394223645042212179496587243807363229440893188331 : Int) = (21935234422024137132802334557317539982670486772 : Int) * 924132204485631933601489 * 91489088244077561426547411 := rfl
  have hBridge23 : ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH4) = N3.frac (21935234422024137132802334557317539982670486772) (9394223645042212179496587243807363229440893188331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9394223645042212179496587243807363229440893188331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65759565515295485256476110706651542606086252318317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9394223645042212179496587243807363229440893188331 + (21935234422024137132802334557317539982670486772 : Int) * 7) * (65759565515295485256476110706651542606086252318317 : Int) = (9547770285996381139426203585708586009319586595735 : Int) * 7 * 9394223645042212179496587243807363229440893188331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH4)) = N3.frac (9547770285996381139426203585708586009319586595735) (65759565515295485256476110706651542606086252318317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65759565515295485256476110706651542606086252318317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65759565515295485256476110706651542606086252318317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9547770285996381139426203585708586009319586595735 : Int) * 65759565515295485256476110706651542606086252318317 = (9547770285996381139426203585708586009319586595735 : Int) * 65759565515295485256476110706651542606086252318317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH4)) = q11EdgeS004G032082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 3 2 q11EdgeS004G032082F01LogH4 q11EdgeS004G032082F01LogH3 q11EdgeS004G032082F01LogH4_exact hBridge32
theorem q11EdgeS004G032082F01LogH2_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 2 4 = q11EdgeS004G032082F01LogH2 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH2 = N3.frac (61682224582523955901333053235348162135506941347175211511824211065127726688) (303852661228336787276517581670954740353940680575425263846651149187265870065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F01LogH3 = N3.frac (9547770285996381139426203585708586009319586595735) (65759565515295485256476110706651542606086252318317) := rfl
  have hInt19 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65759565515295485256476110706651542606086252318317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60770532245667357455303516334190948070788136115085052769330229837453174013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19097492075061094569681 : Int) * (9547770285996381139426203585708586009319586595735 : Int) * (60770532245667357455303516334190948070788136115085052769330229837453174013 : Int) = (182338467371319689205907380231442812943761046418031748498796245534910535 : Int) * 924132204485631933601489 * 65759565515295485256476110706651542606086252318317 := rfl
  have hBridge23 : ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH3) = N3.frac (182338467371319689205907380231442812943761046418031748498796245534910535) (60770532245667357455303516334190948070788136115085052769330229837453174013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60770532245667357455303516334190948070788136115085052769330229837453174013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303852661228336787276517581670954740353940680575425263846651149187265870065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60770532245667357455303516334190948070788136115085052769330229837453174013 + (182338467371319689205907380231442812943761046418031748498796245534910535 : Int) * 5) * (303852661228336787276517581670954740353940680575425263846651149187265870065 : Int) = (61682224582523955901333053235348162135506941347175211511824211065127726688 : Int) * 5 * 60770532245667357455303516334190948070788136115085052769330229837453174013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH3)) = N3.frac (61682224582523955901333053235348162135506941347175211511824211065127726688) (303852661228336787276517581670954740353940680575425263846651149187265870065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303852661228336787276517581670954740353940680575425263846651149187265870065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303852661228336787276517581670954740353940680575425263846651149187265870065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61682224582523955901333053235348162135506941347175211511824211065127726688 : Int) * 303852661228336787276517581670954740353940680575425263846651149187265870065 = (61682224582523955901333053235348162135506941347175211511824211065127726688 : Int) * 303852661228336787276517581670954740353940680575425263846651149187265870065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH3)) = q11EdgeS004G032082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 2 3 q11EdgeS004G032082F01LogH3 q11EdgeS004G032082F01LogH2 q11EdgeS004G032082F01LogH3_exact hBridge32
theorem q11EdgeS004G032082F01LogH1_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 1 5 = q11EdgeS004G032082F01LogH1 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH1 = N3.frac (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369) (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F01LogH2 = N3.frac (61682224582523955901333053235348162135506941347175211511824211065127726688) (303852661228336787276517581670954740353940680575425263846651149187265870065) := rfl
  have hInt19 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303852661228336787276517581670954740353940680575425263846651149187265870065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280800029659768777882402731924005511525051345420705950011817993715076996919487729798092146564526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19097492075061094569681 : Int) * (61682224582523955901333053235348162135506941347175211511824211065127726688 : Int) * (280800029659768777882402731924005511525051345420705950011817993715076996919487729798092146564526785 : Int) = (1177975795136889880291193567056280399630334349269051440075905815581629126905187294727305139346528 : Int) * 924132204485631933601489 * 303852661228336787276517581670954740353940680575425263846651149187265870065 := rfl
  have hBridge23 : ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH2) = N3.frac (1177975795136889880291193567056280399630334349269051440075905815581629126905187294727305139346528) (280800029659768777882402731924005511525051345420705950011817993715076996919487729798092146564526785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280800029659768777882402731924005511525051345420705950011817993715076996919487729798092146564526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280800029659768777882402731924005511525051345420705950011817993715076996919487729798092146564526785 + (1177975795136889880291193567056280399630334349269051440075905815581629126905187294727305139346528 : Int) * 3) * (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 : Int) = (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369 : Int) * 3 * 280800029659768777882402731924005511525051345420705950011817993715076996919487729798092146564526785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH2)) = N3.frac (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369) (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369 : Int) * 842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 = (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369 : Int) * 842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH2)) = q11EdgeS004G032082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 1 4 q11EdgeS004G032082F01LogH2 q11EdgeS004G032082F01LogH1 q11EdgeS004G032082F01LogH2_exact hBridge32
theorem q11EdgeS004G032082F01LogH0_exact : hsum (q11EdgeS004G032082F01LogY ^ 2) 0 6 = q11EdgeS004G032082F01LogH0 := by
  have hBridge1 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt2 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge6 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge8 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082F01LogH0 = N3.frac (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628) (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082F01LogH1 = N3.frac (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369) (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355) := rfl
  have hInt19 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19097492075061094569681 : Int) * (284333957045179447523276312625174352723942348468513104332045711161821884300203291682274061982566369 : Int) * (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) = (1810021830447025392260006311672116511396613039053861454993475831645902755882184136789477268872089426843786163012692552763 : Int) * 924132204485631933601489 * 842400088979306333647208195772016534575154036262117850035453981145230990758463189394276439693580355 := rfl
  have hBridge23 : ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH1) = N3.frac (1810021830447025392260006311672116511396613039053861454993475831645902755882184136789477268872089426843786163012692552763) (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 + (1810021830447025392260006311672116511396613039053861454993475831645902755882184136789477268872089426843786163012692552763 : Int) * 1) * (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) = (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628 : Int) * 1 * 259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH1)) = N3.frac (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628) (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628 : Int) * 259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 = (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628 : Int) * 259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082F01LogY ^ 2) * q11EdgeS004G032082F01LogH1)) = q11EdgeS004G032082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 0 5 q11EdgeS004G032082F01LogH1 q11EdgeS004G032082F01LogH0 q11EdgeS004G032082F01LogH1_exact hBridge32
theorem q11EdgeS004G032082F01LogP0_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F01LogP0 := by
  have hBridge1 : q11EdgeS004G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082F01LogP1_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F01LogP1 := by
  have hBridge1 : q11EdgeS004G032082F01LogP1 = N3.frac (19097492075061094569681) (924132204485631933601489) := rfl
  have hBridge2 : q11EdgeS004G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt4 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge8 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge10 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19097492075061094569681 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 1 * 924132204485631933601489 := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogP0 * (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19097492075061094569681 : Int) * 924132204485631933601489 = (19097492075061094569681 : Int) * 924132204485631933601489 := rfl
  have hBridge19 : (q11EdgeS004G032082F01LogP0 * (q11EdgeS004G032082F01LogY ^ 2)) = q11EdgeS004G032082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 0 q11EdgeS004G032082F01LogP0 q11EdgeS004G032082F01LogP1 q11EdgeS004G032082F01LogP0_exact hBridge19
theorem q11EdgeS004G032082F01LogP2_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F01LogP2 := by
  have hBridge1 : q11EdgeS004G032082F01LogP2 = N3.frac (364714203557021311745620598102594506564441761) (854020331367473834499689749437033020858263017121) := rfl
  have hBridge2 : q11EdgeS004G032082F01LogP1 = N3.frac (19097492075061094569681) (924132204485631933601489) := rfl
  have hBridge3 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt4 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge8 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge10 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge9.trans hBridge8
  have hInt11 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854020331367473834499689749437033020858263017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19097492075061094569681 : Int) * (19097492075061094569681 : Int) * (854020331367473834499689749437033020858263017121 : Int) = (364714203557021311745620598102594506564441761 : Int) * 924132204485631933601489 * 924132204485631933601489 := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogP1 * (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (364714203557021311745620598102594506564441761) (854020331367473834499689749437033020858263017121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854020331367473834499689749437033020858263017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854020331367473834499689749437033020858263017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364714203557021311745620598102594506564441761 : Int) * 854020331367473834499689749437033020858263017121 = (364714203557021311745620598102594506564441761 : Int) * 854020331367473834499689749437033020858263017121 := rfl
  have hBridge19 : (q11EdgeS004G032082F01LogP1 * (q11EdgeS004G032082F01LogY ^ 2)) = q11EdgeS004G032082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 1 q11EdgeS004G032082F01LogP1 q11EdgeS004G032082F01LogP2 q11EdgeS004G032082F01LogP1_exact hBridge19
theorem q11EdgeS004G032082F01LogP3_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F01LogP3 := by
  have hBridge1 : q11EdgeS004G032082F01LogP3 = N3.frac (6965126612092433368990958644808303467430329863964733174084280848241) (789227691502173473445500212132349974945300469027078607393899088798093169) := rfl
  have hBridge2 : q11EdgeS004G032082F01LogP2 = N3.frac (364714203557021311745620598102594506564441761) (854020331367473834499689749437033020858263017121) := rfl
  have hBridge3 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt4 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge8 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge10 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge9.trans hBridge8
  have hInt11 : (854020331367473834499689749437033020858263017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (789227691502173473445500212132349974945300469027078607393899088798093169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364714203557021311745620598102594506564441761 : Int) * (19097492075061094569681 : Int) * (789227691502173473445500212132349974945300469027078607393899088798093169 : Int) = (6965126612092433368990958644808303467430329863964733174084280848241 : Int) * 854020331367473834499689749437033020858263017121 * 924132204485631933601489 := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogP2 * (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (6965126612092433368990958644808303467430329863964733174084280848241) (789227691502173473445500212132349974945300469027078607393899088798093169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (789227691502173473445500212132349974945300469027078607393899088798093169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (789227691502173473445500212132349974945300469027078607393899088798093169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6965126612092433368990958644808303467430329863964733174084280848241 : Int) * 789227691502173473445500212132349974945300469027078607393899088798093169 = (6965126612092433368990958644808303467430329863964733174084280848241 : Int) * 789227691502173473445500212132349974945300469027078607393899088798093169 := rfl
  have hBridge19 : (q11EdgeS004G032082F01LogP2 * (q11EdgeS004G032082F01LogY ^ 2)) = q11EdgeS004G032082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 2 q11EdgeS004G032082F01LogP2 q11EdgeS004G032082F01LogP3 q11EdgeS004G032082F01LogP2_exact hBridge19
theorem q11EdgeS004G032082F01LogP4_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F01LogP4 := by
  have hBridge1 : q11EdgeS004G032082F01LogP4 = N3.frac (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121) (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641) := rfl
  have hBridge2 : q11EdgeS004G032082F01LogP3 = N3.frac (6965126612092433368990958644808303467430329863964733174084280848241) (789227691502173473445500212132349974945300469027078607393899088798093169) := rfl
  have hBridge3 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt4 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge8 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge10 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge9.trans hBridge8
  have hInt11 : (789227691502173473445500212132349974945300469027078607393899088798093169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6965126612092433368990958644808303467430329863964733174084280848241 : Int) * (19097492075061094569681 : Int) * (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 : Int) = (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121 : Int) * 789227691502173473445500212132349974945300469027078607393899088798093169 * 924132204485631933601489 := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogP3 * (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121) (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121 : Int) * 729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 = (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121 : Int) * 729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 := rfl
  have hBridge19 : (q11EdgeS004G032082F01LogP3 * (q11EdgeS004G032082F01LogY ^ 2)) = q11EdgeS004G032082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 3 q11EdgeS004G032082F01LogP3 q11EdgeS004G032082F01LogP4 q11EdgeS004G032082F01LogP3_exact hBridge19
theorem q11EdgeS004G032082F01LogP5_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F01LogP5 := by
  have hBridge1 : q11EdgeS004G032082F01LogP5 = N3.frac (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401) (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449) := rfl
  have hBridge2 : q11EdgeS004G032082F01LogP4 = N3.frac (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121) (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641) := rfl
  have hBridge3 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt4 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge8 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge10 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge9.trans hBridge8
  have hInt11 : (729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133016450276232376844909852093553983071029975416780636073450957523187439589724633560781121 : Int) * (19097492075061094569681 : Int) * (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 : Int) = (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401 : Int) * 729350726389009812681565537464949380584548949144690779251475308350849342648020077397641939128641 * 924132204485631933601489 := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogP4 * (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401) (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401 : Int) * 674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 = (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401 : Int) * 674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 := rfl
  have hBridge19 : (q11EdgeS004G032082F01LogP4 * (q11EdgeS004G032082F01LogY ^ 2)) = q11EdgeS004G032082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 4 q11EdgeS004G032082F01LogP4 q11EdgeS004G032082F01LogP5 q11EdgeS004G032082F01LogP4_exact hBridge19
theorem q11EdgeS004G032082F01LogP6_exact : (q11EdgeS004G032082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F01LogP6 := by
  have hBridge1 : q11EdgeS004G032082F01LogP6 = N3.frac (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081) (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561) := rfl
  have hBridge2 : q11EdgeS004G032082F01LogP5 = N3.frac (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401) (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449) := rfl
  have hBridge3 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hInt4 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge8 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge10 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge9.trans hBridge8
  have hInt11 : (674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2540280605003105960444199955091368946172572155159081154631729000787514708062843987060534898783797408345723792401 : Int) * (19097492075061094569681 : Int) * (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 : Int) = (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081 : Int) * 674016494621072603100987694661443952473343489723649118812817989645111167510650630568314778679226259729504516817600146449 * 924132204485631933601489 := rfl
  have hBridge15 : (q11EdgeS004G032082F01LogP5 * (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081) (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081 : Int) * 622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 = (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081 : Int) * 622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 := rfl
  have hBridge19 : (q11EdgeS004G032082F01LogP5 * (q11EdgeS004G032082F01LogY ^ 2)) = q11EdgeS004G032082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01LogY ^ 2) 5 q11EdgeS004G032082F01LogP5 q11EdgeS004G032082F01LogP6 q11EdgeS004G032082F01LogP5_exact hBridge19
def q11EdgeS004G032082F01LogPositive : QI := ⟨((1365084658919 : Rat) / 549755813888), ((2730169317891 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F01LogPositive_exact : logPos q11EdgeS004G032082F01LogArgument q11EdgeS004G032082F01LogK = q11EdgeS004G032082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082F01LogArgument q11EdgeS004G032082F01LogK q11EdgeS004G032082F01LogDown q11EdgeS004G032082F01LogUp q11EdgeS004G032082F01LogY q11EdgeS004G032082F01LogH0 q11EdgeS004G032082F01LogP6 q11EdgeS004G032082F01LogPositive
    q11EdgeS004G032082F01LogDown_exact q11EdgeS004G032082F01LogUp_exact q11EdgeS004G032082F01LogY_exact q11EdgeS004G032082F01LogH0_exact q11EdgeS004G032082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F01LogDown = N3.frac (411562137929) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082F01LogUp = N3.frac (823124275859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082F01LogY = N3.frac (-138193675959) (961317951817) := rfl
  have hBridge7 : q11EdgeS004G032082F01LogH0 = N3.frac (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628) (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865) := rfl
  have hBridge8 : q11EdgeS004G032082F01LogP6 = N3.frac (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081) (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411562137929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411562137928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961317951817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961317951816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138193675959 : Int) * 1 < (0 : Int) * 961317951817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138193675958 rfl
  have hBridge16 : q11EdgeS004G032082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082F01LogY) = N3.frac (138193675959) (961317951817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138193675959) (961317951817))
  have hInt18 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138193675959 : Int) * (261306372259559977586140268756328038213633856582658772197928401845013702247482676905590667060374199422703025137788748935628 : Int) * (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) = (-36110888134059458182464371310033168843601086392455425463789315775652561308303531075757089479236007204305066723780609696206181982167252 : Int) * 961317951817 * 259496350429112952193880262444655921702237243543604910742934926013367799491600492768801189791502109995859238974776056382865 := rfl
  have hBridge22 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0) = N3.frac (-36110888134059458182464371310033168843601086392455425463789315775652561308303531075757089479236007204305066723780609696206181982167252) (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36110888134059458182464371310033168843601086392455425463789315775652561308303531075757089479236007204305066723780609696206181982167252 : Int) * (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) = (-72221776268118916364928742620066337687202172784910850927578631551305122616607062151514178958472014408610133447561219392412363964334504 : Int) * 1 * 249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) = N3.frac (-72221776268118916364928742620066337687202172784910850927578631551305122616607062151514178958472014408610133447561219392412363964334504) (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (598786061360278663659776524009970555895718399237434948824163214535853491169890728691096930761799943747359510944761227430773642769687737261781642377178423337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138193675959 : Int) * (48512988722478218780400027216394558954300425026319842462645660963328812999508222966056525569278999856026877978435007755248222472794081 : Int) * (598786061360278663659776524009970555895718399237434948824163214535853491169890728691096930761799943747359510944761227430773642769687737261781642377178423337 : Int) = (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * 961317951817 * 622880349033849903109862090954768020955922965092374402507847611894789211370763160752818843831978904070868376324392348701439253453212450404462561 := rfl
  have hBridge32 : ((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) = N3.frac (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679) (598786061360278663659776524009970555895718399237434948824163214535853491169890728691096930761799943747359510944761227430773642769687737261781642377178423337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (961317951817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138193675959 : Int) * (-138193675959 : Int) * (924132204485631933601489 : Int) = (19097492075061094569681 : Int) * 961317951817 * 961317951817 := rfl
  have hBridge37 : (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) = N3.frac (19097492075061094569681) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082F01LogY ^ 2) = (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogY) := pow_two q11EdgeS004G032082F01LogY
  have hBridge39 : (q11EdgeS004G032082F01LogY ^ 2) = N3.frac (19097492075061094569681) (924132204485631933601489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 924132204485631933601489 - (19097492075061094569681 : Int) * 1) * (924132204485631933601489 : Int) = (905034712410570839031808 : Int) * 1 * 924132204485631933601489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2)) = N3.frac (905034712410570839031808) (924132204485631933601489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (598786061360278663659776524009970555895718399237434948824163214535853491169890728691096930761799943747359510944761227430773642769687737261781642377178423337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (924132204485631933601489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (586411952974076697805983706218579786478767138570517033407253406725150436740317833381527546091561477169773018384251540486251488133203929265962401632893272064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (905034712410570839031808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * 924132204485631933601489 * (586411952974076697805983706218579786478767138570517033407253406725150436740317833381527546091561477169773018384251540486251488133203929265962401632893272064 : Int) = (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * 598786061360278663659776524009970555895718399237434948824163214535853491169890728691096930761799943747359510944761227430773642769687737261781642377178423337 * (905034712410570839031808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))) = N3.frac (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679) (586411952974076697805983706218579786478767138570517033407253406725150436740317833381527546091561477169773018384251540486251488133203929265962401632893272064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (586411952974076697805983706218579786478767138570517033407253406725150436740317833381527546091561477169773018384251540486251488133203929265962401632893272064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * (293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 : Int) = (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * 1 * 586411952974076697805983706218579786478767138570517033407253406725150436740317833381527546091561477169773018384251540486251488133203929265962401632893272064 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2)))) = N3.frac (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679) (293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G032082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G032082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G032082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((823124275859 : Int) * 549755813888 - (411562137929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G032082F01LogUp - q11EdgeS004G032082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823124275858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411562137929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (823124275858 : Int) = (1 : Int) * 1099511627776 * (411562137929 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082F01LogUp - q11EdgeS004G032082F01LogDown) / q11EdgeS004G032082F01LogDown) = N3.frac (1) (823124275858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72221776268118916364928742620066337687202172784910850927578631551305122616607062151514178958472014408610133447561219392412363964334504 : Int) * 293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 - (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * 249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705) * (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) = (-32681607259879909240104195983510939110543382262840714021362139557332229573827048420536469032836217144304204224411125842468809113996362498909619993826375443031 : Int) * 249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 * 293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) = N3.frac (-32681607259879909240104195983510939110543382262840714021362139557332229573827048420536469032836217144304204224411125842468809113996362498909619993826375443031) (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32681607259879909240104195983510939110543382262840714021362139557332229573827048420536469032836217144304204224411125842468809113996362498909619993826375443031 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320) * (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 : Int) = (26731503721724235030565466856492716816072584538594482209069791038443816328201984035076491477049218615790177452174217559244954253393272664316267267142430395731829277889901401 : Int) * 112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogK : Rat) * L2.lo)) = N3.frac (26731503721724235030565466856492716816072584538594482209069791038443816328201984035076491477049218615790177452174217559244954253393272664316267267142430395731829277889901401) (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72221776268118916364928742620066337687202172784910850927578631551305122616607062151514178958472014408610133447561219392412363964334504 : Int) * 293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 + (6704188243316776345574109541537210452421314825623218355574783033003637765622146190927137350598340111367386028546280451670424838016046923047198679 : Int) * 249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705) * (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) = (-32681607254717684292750278197418874763559730214476301605632261423539646638414247341007416465822321384343482338658238600488173166210135373637263863080032460201 : Int) * 249458500098501352251167210575039055968095027109954079924061302878485166169565719603731879088839497653053245962268057448228291374415705 * 293205976487038348902991853109289893239383569285258516703626703362575218370158916690763773045780738584886509192125770243125744066601964632981200816446636032 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) = N3.frac (-32681607254717684292750278197418874763559730214476301605632261423539646638414247341007416465822321384343482338658238600488173166210135373637263863080032460201) (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823124275858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32681607254717684292750278197418874763559730214476301605632261423539646638414247341007416465822321384343482338658238600488173166210135373637263863080032460201 : Int) * 823124275858 + (1 : Int) * 112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320) * (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) = (-32681607254580543031997346858342965752712070937765174340242503193864688115615880051315331940226067368312865772768583247405986240549259888889094347037308149161 : Int) * 112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 * 823124275858 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogUp - q11EdgeS004G032082F01LogDown) / q11EdgeS004G032082F01LogDown)) = N3.frac (-32681607254580543031997346858342965752712070937765174340242503193864688115615880051315331940226067368312865772768583247405986240549259888889094347037308149161) (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32681607254580543031997346858342965752712070937765174340242503193864688115615880051315331940226067368312865772768583247405986240549259888889094347037308149161 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320) * (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 : Int) = (26731503722229621975198796851548679608959501536395676029709237970298716647676657639316861553123837385216057375244461865092460595098878771665180392433456923079850885218061479 : Int) * 112884300947509764327651863447076608897162674174824528930896280794591459072511182925944052622625584355181306038968421543603411465641756383697762314331954872320 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogUp - q11EdgeS004G032082F01LogDown) / q11EdgeS004G032082F01LogDown)) + ((q11EdgeS004G032082F01LogK : Rat) * L2.hi)) = N3.frac (26731503722229621975198796851548679608959501536395676029709237970298716647676657639316861553123837385216057375244461865092460595098878771665180392433456923079850885218061479) (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2730169317838 : Int) * 10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 ≤ (26731503721724235030565466856492716816072584538594482209069791038443816328201984035076491477049218615790177452174217559244954253393272664316267267142430395731829277889901401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5351724837472990127743831361801853849256732817576700189650119449637877958358893930937520724825015850762831393123081084434676607907383170067592898306236106860135925652914176 rfl
  have hInt115 : (26731503721724235030565466856492716816072584538594482209069791038443816328201984035076491477049218615790177452174217559244954253393272664316267267142430395731829277889901401 : Int) * 1099511627776 < ((2730169317838 : Int)+1) * 10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5413761016438387238098211889910621822240867182311198153521599223552378071963293771808303385456507315434116280576147349517980277777751372750263157366595893139864074347085823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogK : Rat) * L2.lo))) = N3.frac (2730169317838) 1099511627776 := root129_rdn_cert (2730169317838 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2730169317891 : Int)-1) * 10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 < (26731503722229621975198796851548679608959501536395676029709237970298716647676657639316861553123837385216057375244461865092460595098878771665180392433456923079850885218061479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1225282584613217431305264894738381477975163390756867584871145751565372186235251705599702600277066404603524673150095518110365828170853316687088813738790033465313490532040703 rfl
  have hInt119 : (26731503722229621975198796851548679608959501536395676029709237970298716647676657639316861553123837385216057375244461865092460595098878771665180392433456923079850885218061479 : Int) * 1099511627776 ≤ (2730169317891 : Int) * 10765485853911377365842043251712475671497599999887898343171718673190256030322187702745824110281523166196947673699228433952656885685134542817856055672832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9540203269298159934536778356974094193522436609131030758300572921624883844086935997146121510004456761593423000549132915842291057514281226130767241934041966534686509467959296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogUp - q11EdgeS004G032082F01LogDown) / q11EdgeS004G032082F01LogDown)) + ((q11EdgeS004G032082F01LogK : Rat) * L2.hi))) = N3.frac (2730169317891) 1099511627776 := root129_rup_cert (2730169317891 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082F01LogPositive.lo = N3.frac (1365084658919) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G032082F01LogPositive.hi = N3.frac (2730169317891) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2730169317838 : Int) * 549755813888 = (1365084658919 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogK : Rat) * L2.lo))) = q11EdgeS004G032082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2730169317891 : Int) * 1099511627776 = (2730169317891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082F01LogY * q11EdgeS004G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082F01LogY) * q11EdgeS004G032082F01LogP6) / ((1 : Rat) - (q11EdgeS004G032082F01LogY ^ 2))))) + ((q11EdgeS004G032082F01LogUp - q11EdgeS004G032082F01LogDown) / q11EdgeS004G032082F01LogDown)) + ((q11EdgeS004G032082F01LogK : Rat) * L2.hi))) = q11EdgeS004G032082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082F01LogValue : QI := ⟨((1365084658919 : Rat) / 549755813888), ((2730169317891 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082F01LogValue_exact : logI q11EdgeS004G032082F01LogArgument = q11EdgeS004G032082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082F01LogArgument q11EdgeS004G032082F01LogK q11EdgeS004G032082F01LogPositive q11EdgeS004G032082F01LogValue q11EdgeS004G032082F01LogK_exact q11EdgeS004G032082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F01LogArgument = N3.frac (1959322592936351850098258984888692520460761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (1959322592936351850098258984888692520460761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959322592936351850098258984888692520460760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F01LogPositive.lo = N3.frac (1365084658919) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G032082F01LogPositive.hi = N3.frac (2730169317891) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082F01LogValue.lo = N3.frac (1365084658919) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G032082F01LogValue.hi = N3.frac (2730169317891) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1365084658919 : Int) * 549755813888 = (1365084658919 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G032082F01LogPositive.lo = q11EdgeS004G032082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2730169317891 : Int) * 1099511627776 = (2730169317891 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082F01LogPositive.hi = q11EdgeS004G032082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082F01AtanMagnitude : Rat := ((1344858265109434612069 : Rat) / 388173723612500000000)
def q11EdgeS004G032082F01AtanReduced : Rat := ((388173723612500000000 : Rat) / 1344858265109434612069)
def q11EdgeS004G032082F01AtanRatio : Rat := ((207836629340565387931 : Rat) / 5767606784050238448276)
def q11EdgeS004G032082F01AtanDown : Rat := ((39621076677 : Rat) / 1099511627776)
def q11EdgeS004G032082F01AtanUp : Rat := ((19810538339 : Rat) / 549755813888)
def q11EdgeS004G032082F01AtanIndex : Nat := 1
theorem q11EdgeS004G032082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082F01AtanArgument = q11EdgeS004G032082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082F01AtanArgument = N3.frac (1344858265109434612069) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (1344858265109434612069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344858265109434612069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082F01AtanMagnitude = N3.frac (1344858265109434612069) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1344858265109434612069 : Int) * 388173723612500000000 = (1344858265109434612069 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082F01AtanArgument = q11EdgeS004G032082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082F01AtanMagnitude = q11EdgeS004G032082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G032082F01AtanMagnitude = N3.frac (1344858265109434612069) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (1344858265109434612069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956684541496934612068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (1344858265109434612069 : Int) = (388173723612500000000 : Int) * 1 * (1344858265109434612069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082F01AtanMagnitude) = N3.frac (388173723612500000000) (1344858265109434612069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082F01AtanReduced = N3.frac (388173723612500000000) (1344858265109434612069) := rfl
  have hInt14 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 1344858265109434612069 = (388173723612500000000 : Int) * 1344858265109434612069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082F01AtanMagnitude) = q11EdgeS004G032082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082F01AtanIndex_exact : atIdx q11EdgeS004G032082F01AtanReduced = q11EdgeS004G032082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G032082F01AtanReduced = N3.frac (388173723612500000000) (1344858265109434612069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1344858265109434612069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344858265109434612068 rfl
  have hInt12 : (1 : Int) * 1344858265109434612069 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1760531523790565387931 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1344858265109434612069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344858265109434612068 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (388173723612500000000 : Int) * 8 < (3 : Int) * 1344858265109434612069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929185006428303836206 rfl
  have hBridge25 : q11EdgeS004G032082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G032082F01AtanIndex]
theorem q11EdgeS004G032082F01AtanRatio_exact : (q11EdgeS004G032082F01AtanReduced - (q11EdgeS004G032082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082F01AtanReduced * ((q11EdgeS004G032082F01AtanIndex : Rat) / 4)) = q11EdgeS004G032082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G032082F01AtanReduced = N3.frac (388173723612500000000) (1344858265109434612069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G032082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G032082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5379433060437738448276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 4 - (1 : Int) * 1344858265109434612069) * (5379433060437738448276 : Int) = (207836629340565387931 : Int) * 1344858265109434612069 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082F01AtanReduced - ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (207836629340565387931) (5379433060437738448276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (1 : Int) * (1344858265109434612069 : Int) = (97043430903125000000 : Int) * 1344858265109434612069 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082F01AtanReduced * ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (97043430903125000000) (1344858265109434612069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1344858265109434612069 + (97043430903125000000 : Int) * 1) * (1344858265109434612069 : Int) = (1441901696012559612069 : Int) * 1 * 1344858265109434612069 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082F01AtanReduced * ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1441901696012559612069) (1344858265109434612069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5379433060437738448276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1344858265109434612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5767606784050238448276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1441901696012559612069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (207836629340565387931 : Int) * 1344858265109434612069 * (5767606784050238448276 : Int) = (207836629340565387931 : Int) * 5379433060437738448276 * (1441901696012559612069 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082F01AtanReduced - ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F01AtanReduced * ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (207836629340565387931) (5767606784050238448276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082F01AtanRatio = N3.frac (207836629340565387931) (5767606784050238448276) := rfl
  have hInt35 : (5767606784050238448276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5767606784050238448276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (207836629340565387931 : Int) * 5767606784050238448276 = (207836629340565387931 : Int) * 5767606784050238448276 := rfl
  have hBridge38 : ((q11EdgeS004G032082F01AtanReduced - ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082F01AtanReduced * ((q11EdgeS004G032082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082F01AtanDown_exact : rdn q11EdgeS004G032082F01AtanRatio = q11EdgeS004G032082F01AtanDown := by
  have hBridge1 : q11EdgeS004G032082F01AtanRatio = N3.frac (207836629340565387931) (5767606784050238448276) := rfl
  have hInt2 : 0 < (5767606784050238448276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39621076677 : Int) * 5767606784050238448276 ≤ (207836629340565387931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4082332972901820312604 rfl
  have hInt4 : (207836629340565387931 : Int) * 1099511627776 < ((39621076677 : Int)+1) * 5767606784050238448276 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1685273811148418135671 rfl
  have hBridge5 : (rdn q11EdgeS004G032082F01AtanRatio) = N3.frac (39621076677) 1099511627776 := root129_rdn_cert (39621076677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39621076677 : Int) * 1099511627776 = (39621076677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082F01AtanRatio) = q11EdgeS004G032082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082F01AtanUp_exact : rup q11EdgeS004G032082F01AtanRatio = q11EdgeS004G032082F01AtanUp := by
  have hBridge1 : q11EdgeS004G032082F01AtanRatio = N3.frac (207836629340565387931) (5767606784050238448276) := rfl
  have hInt2 : 0 < (5767606784050238448276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39621076678 : Int)-1) * 5767606784050238448276 < (207836629340565387931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4082332972901820312603 rfl
  have hInt4 : (207836629340565387931 : Int) * 1099511627776 ≤ (39621076678 : Int) * 5767606784050238448276 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685273811148418135672 rfl
  have hBridge5 : (rup q11EdgeS004G032082F01AtanRatio) = N3.frac (39621076678) 1099511627776 := root129_rup_cert (39621076678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082F01AtanUp = N3.frac (19810538339) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39621076678 : Int) * 549755813888 = (19810538339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082F01AtanRatio) = q11EdgeS004G032082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082F01AtanH0 : Rat := ((141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G032082F01AtanH1 : Rat := ((117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G032082F01AtanH2 : Rat := ((19417309188426129143427786374776183955880062801725578826165065845142778451 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G032082F01AtanH3 : Rat := ((16060298462180127553050548607842808572599716837911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G032082F01AtanH4 : Rat := ((13284055548307518501506975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082F01AtanP1 : Rat := ((1569829717044713362329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082F01AtanP2 : Rat := ((2464365340516684818864104346556764436304241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082F01AtanP3 : Rat := ((3868633945198106023357185180189439871338807566736169969512337289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082F01AtanP4 : Rat := ((6073096531539915918892717045640309557559676271433631561953732290195951233638714586081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082F01AtanP5 : Rat := ((9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082F01AtanP6 : Rat := ((14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082F01AtanH6_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 6 0 = q11EdgeS004G032082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082F01AtanH5_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 5 1 = q11EdgeS004G032082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1569829717044713362329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH6)) = q11EdgeS004G032082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F01AtanDown ^ 2) 5 0 q11EdgeS004G032082F01AtanH6 q11EdgeS004G032082F01AtanH5 q11EdgeS004G032082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2cdd767b5fa5f09a : q11EdgeS004G032082F01AtanH4 = N3.frac (13284055548307518501506975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanH4_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 4 2 = q11EdgeS004G032082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH4 = N3.frac (13284055548307518501506975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cdd767b5fa5f09a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1569829717044713362329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1569829717044713362329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH5) = N3.frac (-1569829717044713362329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1569829717044713362329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284055548307518501506975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH5)) = N3.frac (13284055548307518501506975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284055548307518501506975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284055548307518501506975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH5)) = q11EdgeS004G032082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F01AtanDown ^ 2) 4 1 q11EdgeS004G032082F01AtanH5 q11EdgeS004G032082F01AtanH4 q11EdgeS004G032082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f199265b863d2b2a : q11EdgeS004G032082F01AtanH3 = N3.frac (16060298462180127553050548607842808572599716837911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanH3_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 3 3 = q11EdgeS004G032082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH3 = N3.frac (16060298462180127553050548607842808572599716837911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f199265b863d2b2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F01AtanH4 = N3.frac (13284055548307518501506975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cdd767b5fa5f09a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1569829717044713362329 : Int) * (13284055548307518501506975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2317078351400649598569221719472091945077304975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH4) = N3.frac (-2317078351400649598569221719472091945077304975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2317078351400649598569221719472091945077304975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060298462180127553050548607842808572599716837911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH4)) = N3.frac (16060298462180127553050548607842808572599716837911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060298462180127553050548607842808572599716837911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060298462180127553050548607842808572599716837911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH4)) = q11EdgeS004G032082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F01AtanDown ^ 2) 3 2 q11EdgeS004G032082F01AtanH4 q11EdgeS004G032082F01AtanH3 q11EdgeS004G032082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04c5e940c3dd3c5b : q11EdgeS004G032082F01AtanH2 = N3.frac (19417309188426129143427786374776183955880062801725578826165065845142778451) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanH2_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 2 4 = q11EdgeS004G032082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH2 = N3.frac (19417309188426129143427786374776183955880062801725578826165065845142778451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04c5e940c3dd3c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F01AtanH3 = N3.frac (16060298462180127553050548607842808572599716837911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f199265b863d2b2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1569829717044713362329 : Int) * (16060298462180127553050548607842808572599716837911 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-3601704827219696397697226679183943644452012781245942634520473815207817 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH3) = N3.frac (-3601704827219696397697226679183943644452012781245942634520473815207817) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-3601704827219696397697226679183943644452012781245942634520473815207817 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19417309188426129143427786374776183955880062801725578826165065845142778451 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH3)) = N3.frac (19417309188426129143427786374776183955880062801725578826165065845142778451) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19417309188426129143427786374776183955880062801725578826165065845142778451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19417309188426129143427786374776183955880062801725578826165065845142778451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH3)) = q11EdgeS004G032082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F01AtanDown ^ 2) 2 3 q11EdgeS004G032082F01AtanH3 q11EdgeS004G032082F01AtanH2 q11EdgeS004G032082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_596a1bae5ab6aa44 : q11EdgeS004G032082F01AtanH1 = N3.frac (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanH1_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 1 5 = q11EdgeS004G032082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH1 = N3.frac (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_596a1bae5ab6aa44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F01AtanH2 = N3.frac (19417309188426129143427786374776183955880062801725578826165065845142778451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04c5e940c3dd3c5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1569829717044713362329 : Int) * (19417309188426129143427786374776183955880062801725578826165065845142778451 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-30481868989036703169829012740292385819020916373474314318460728203448422815023040024617336372379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH2) = N3.frac (-30481868989036703169829012740292385819020916373474314318460728203448422815023040024617336372379) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-30481868989036703169829012740292385819020916373474314318460728203448422815023040024617336372379 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH2)) = N3.frac (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH2)) = q11EdgeS004G032082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F01AtanDown ^ 2) 1 4 q11EdgeS004G032082F01AtanH2 q11EdgeS004G032082F01AtanH1 q11EdgeS004G032082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3023abd454675fd : q11EdgeS004G032082F01AtanH0 = N3.frac (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanH0_exact : hsum (-q11EdgeS004G032082F01AtanDown ^ 2) 0 6 = q11EdgeS004G032082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge8 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (-1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082F01AtanH0 = N3.frac (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3023abd454675fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082F01AtanH1 = N3.frac (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_596a1bae5ab6aa44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1569829717044713362329 : Int) * (117387841368682944422216706801104489145691685980495479404131906245611739649490161131189062772394543 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-61426307266763081463064092372574326883855231577524615325778834336587572229835438208020865106754269972126111153367123549 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH1) = N3.frac (-61426307266763081463064092372574326883855231577524615325778834336587572229835438208020865106754269972126111153367123549) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-61426307266763081463064092372574326883855231577524615325778834336587572229835438208020865106754269972126111153367123549 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH1)) = N3.frac (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082F01AtanDown ^ 2)) * q11EdgeS004G032082F01AtanH1)) = q11EdgeS004G032082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082F01AtanDown ^ 2) 0 5 q11EdgeS004G032082F01AtanH1 q11EdgeS004G032082F01AtanH0 q11EdgeS004G032082F01AtanH1_exact hBridge33
theorem q11EdgeS004G032082F01AtanP0_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a60f334a472c3ff5 : q11EdgeS004G032082F01AtanP1 = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanP1_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP1 = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a60f334a472c3ff5
  have hBridge2 : q11EdgeS004G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge10 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1569829717044713362329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01AtanP0 * (q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1569829717044713362329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1569829717044713362329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F01AtanP0 * (q11EdgeS004G032082F01AtanDown ^ 2)) = q11EdgeS004G032082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01AtanDown ^ 2) 0 q11EdgeS004G032082F01AtanP0 q11EdgeS004G032082F01AtanP1 q11EdgeS004G032082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b6867624b2be4e7 : q11EdgeS004G032082F01AtanP2 = N3.frac (2464365340516684818864104346556764436304241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanP2_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP2 = N3.frac (2464365340516684818864104346556764436304241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b6867624b2be4e7
  have hBridge2 : q11EdgeS004G032082F01AtanP1 = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a60f334a472c3ff5
  have hBridge3 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge10 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1569829717044713362329 : Int) * (1569829717044713362329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2464365340516684818864104346556764436304241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01AtanP1 * (q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (2464365340516684818864104346556764436304241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2464365340516684818864104346556764436304241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2464365340516684818864104346556764436304241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F01AtanP1 * (q11EdgeS004G032082F01AtanDown ^ 2)) = q11EdgeS004G032082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01AtanDown ^ 2) 1 q11EdgeS004G032082F01AtanP1 q11EdgeS004G032082F01AtanP2 q11EdgeS004G032082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84b915700696c24b : q11EdgeS004G032082F01AtanP3 = N3.frac (3868633945198106023357185180189439871338807566736169969512337289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanP3_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP3 = N3.frac (3868633945198106023357185180189439871338807566736169969512337289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84b915700696c24b
  have hBridge2 : q11EdgeS004G032082F01AtanP2 = N3.frac (2464365340516684818864104346556764436304241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b6867624b2be4e7
  have hBridge3 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge10 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2464365340516684818864104346556764436304241 : Int) * (1569829717044713362329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3868633945198106023357185180189439871338807566736169969512337289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01AtanP2 * (q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (3868633945198106023357185180189439871338807566736169969512337289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3868633945198106023357185180189439871338807566736169969512337289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3868633945198106023357185180189439871338807566736169969512337289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F01AtanP2 * (q11EdgeS004G032082F01AtanDown ^ 2)) = q11EdgeS004G032082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01AtanDown ^ 2) 2 q11EdgeS004G032082F01AtanP2 q11EdgeS004G032082F01AtanP3 q11EdgeS004G032082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09f45f523eb9eac6 : q11EdgeS004G032082F01AtanP4 = N3.frac (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanP4_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP4 = N3.frac (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09f45f523eb9eac6
  have hBridge2 : q11EdgeS004G032082F01AtanP3 = N3.frac (3868633945198106023357185180189439871338807566736169969512337289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84b915700696c24b
  have hBridge3 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge10 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3868633945198106023357185180189439871338807566736169969512337289 : Int) * (1569829717044713362329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01AtanP3 * (q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F01AtanP3 * (q11EdgeS004G032082F01AtanDown ^ 2)) = q11EdgeS004G032082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01AtanDown ^ 2) 3 q11EdgeS004G032082F01AtanP3 q11EdgeS004G032082F01AtanP4 q11EdgeS004G032082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_18c68283a82c80bf : q11EdgeS004G032082F01AtanP5 = N3.frac (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanP5_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP5 = N3.frac (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18c68283a82c80bf
  have hBridge2 : q11EdgeS004G032082F01AtanP4 = N3.frac (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09f45f523eb9eac6
  have hBridge3 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge10 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6073096531539915918892717045640309557559676271433631561953732290195951233638714586081 : Int) * (1569829717044713362329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01AtanP4 * (q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F01AtanP4 * (q11EdgeS004G032082F01AtanDown ^ 2)) = q11EdgeS004G032082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01AtanDown ^ 2) 4 q11EdgeS004G032082F01AtanP4 q11EdgeS004G032082F01AtanP5 q11EdgeS004G032082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2551d364ad73ba0 : q11EdgeS004G032082F01AtanP6 = N3.frac (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanP6_exact : (q11EdgeS004G032082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G032082F01AtanP6 = N3.frac (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2551d364ad73ba0
  have hBridge2 : q11EdgeS004G032082F01AtanP5 = N3.frac (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18c68283a82c80bf
  have hBridge3 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39621076677 : Int) * (39621076677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1569829717044713362329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082F01AtanDown ^ 2) = (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanDown) := pow_two q11EdgeS004G032082F01AtanDown
  have hBridge10 : (q11EdgeS004G032082F01AtanDown ^ 2) = N3.frac (1569829717044713362329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9533727409692536346832886389926248270277291402851160505348651248517999442674262740829810747446257013142649 : Int) * (1569829717044713362329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082F01AtanP5 * (q11EdgeS004G032082F01AtanDown ^ 2)) = N3.frac (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082F01AtanP5 * (q11EdgeS004G032082F01AtanDown ^ 2)) = q11EdgeS004G032082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082F01AtanDown ^ 2) 5 q11EdgeS004G032082F01AtanP5 q11EdgeS004G032082F01AtanP6 q11EdgeS004G032082F01AtanP5_exact hBridge19
def q11EdgeS004G032082F01AtanSeries : QI := ⟨((6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417 : Rat) / (55 * 2 ^ 520)), ((6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS004G032082F01AtanShifted : QI := ⟨((5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321 : Rat) / (5245208740234375 * 2 ^ 520)), ((5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G032082F01AtanPositive : QI := ⟨((23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433 : Rat) / (5245208740234375 * 2 ^ 520)), ((23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G032082F01AtanValue : QI := ⟨((1418147997241 : Rat) / 1099511627776), ((1418147997243 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_335dfeab24806aec : q11EdgeS004G032082F01AtanSeries.lo = N3.frac (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb69f38c090084af : q11EdgeS004G032082F01AtanSeries.hi = N3.frac (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanSeries_exact : atser q11EdgeS004G032082F01AtanRatio = q11EdgeS004G032082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082F01AtanRatio q11EdgeS004G032082F01AtanDown q11EdgeS004G032082F01AtanUp q11EdgeS004G032082F01AtanH0 q11EdgeS004G032082F01AtanP6 q11EdgeS004G032082F01AtanSeries
    q11EdgeS004G032082F01AtanDown_exact q11EdgeS004G032082F01AtanUp_exact q11EdgeS004G032082F01AtanH0_exact q11EdgeS004G032082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F01AtanDown = N3.frac (39621076677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082F01AtanUp = N3.frac (19810538339) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082F01AtanH0 = N3.frac (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3023abd454675fd
  have hBridge7 : q11EdgeS004G032082F01AtanP6 = N3.frac (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2551d364ad73ba0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39621076677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39621076677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (39621076677 : Int) * (141962316987513209349612490367793078761249963374029768590360485775399031638696430266422473565300826459002548347347745012131 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (5624699846606840519191349781099253504869384975205875091799239009978052832828340223912108363606789611703610365008664634708686646168687 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanH0) = N3.frac (5624699846606840519191349781099253504869384975205875091799239009978052832828340223912108363606789611703610365008664634708686646168687) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39621076677 : Int) * (14966328601939062398376384891954014833766804988960888341029450819126496720245939134979020525480784069726052761583837579699869521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (592982053110605802167558266110174382086669989204925495513963196019811384715253372764878825026430977916696050851260828709202628938436261717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) = N3.frac (592982053110605802167558266110174382086669989204925495513963196019811384715253372764878825026430977916696050851260828709202628938436261717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (592982053110605802167558266110174382086669989204925495513963196019811384715253372764878825026430977916696050851260828709202628938436261717 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45614004085431215551350635854628798622051537631148115039535630463062414208865644058836832694340844455130465450096986823784817610648943209 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) / (13 : Rat)) = N3.frac (45614004085431215551350635854628798622051537631148115039535630463062414208865644058836832694340844455130465450096986823784817610648943209) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((5624699846606840519191349781099253504869384975205875091799239009978052832828340223912108363606789611703610365008664634708686646168687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (45614004085431215551350635854628798622051537631148115039535630463062414208865644058836832694340844455130465450096986823784817610648943209 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanH0) - ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) / (13 : Rat))) = N3.frac (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((5624699846606840519191349781099253504869384975205875091799239009978052832828340223912108363606789611703610365008664634708686646168687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (45614004085431215551350635854628798622051537631148115039535630463062414208865644058836832694340844455130465450096986823784817610648943209 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (6799844872145453672864475106467345293369712307913662671431370065298337515484538744951926041867158546608994739575294312941233230283547979977349825105048587407 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanH0) + ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) / (13 : Rat))) = N3.frac (6799844872145453672864475106467345293369712307913662671431370065298337515484538744951926041867158546608994739575294312941233230283547979977349825105048587407) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19810538339 : Int) * 1099511627776 - (39621076677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G032082F01AtanUp - q11EdgeS004G032082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((6799844872145453672864475106467345293369712307913662671431370065298337515484538744951926041867158546608994739575294312941233230283547979977349825105048587407 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanH0) + ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F01AtanUp - q11EdgeS004G032082F01AtanDown)) = N3.frac (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082F01AtanSeries.lo = N3.frac (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_335dfeab24806aec
  have hBridge52 : q11EdgeS004G032082F01AtanSeries.hi = N3.frac (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb69f38c090084af
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanH0) - ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) / (13 : Rat))) = q11EdgeS004G032082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanH0) + ((q11EdgeS004G032082F01AtanDown * q11EdgeS004G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G032082F01AtanUp - q11EdgeS004G032082F01AtanDown)) = q11EdgeS004G032082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7702990b51fdb7d1 : q11EdgeS004G032082F01AtanShifted.lo = N3.frac (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_740122880e6acec8 : q11EdgeS004G032082F01AtanShifted.hi = N3.frac (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanShifted_exact : atanS q11EdgeS004G032082F01AtanReduced = q11EdgeS004G032082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082F01AtanReduced q11EdgeS004G032082F01AtanRatio q11EdgeS004G032082F01AtanIndex q11EdgeS004G032082F01AtanSeries q11EdgeS004G032082F01AtanShifted
    q11EdgeS004G032082F01AtanIndex_exact q11EdgeS004G032082F01AtanRatio_exact q11EdgeS004G032082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082F01AtanSeries.lo = N3.frac (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_335dfeab24806aec
  have hBridge9 : q11EdgeS004G032082F01AtanSeries.hi = N3.frac (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb69f38c090084af
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((244978663126864154172 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (6799844872145453667846934657069911582721142363904494823005700925872044861135619394015060478891937700136943143197801422876882030772879429361019887933664834417 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G032082F01AtanSeries.lo) = N3.frac (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((244978663126864154174 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (6799844872317149843131854679193333141008336454729835569277943478595591148263934190587013150973775382277486797989084794152910594542797618639710680796894547087 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G032082F01AtanSeries.hi) = N3.frac (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082F01AtanShifted.lo = N3.frac (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7702990b51fdb7d1
  have hBridge21 : q11EdgeS004G032082F01AtanShifted.hi = N3.frac (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_740122880e6acec8
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G032082F01AtanSeries.lo) = q11EdgeS004G032082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt27 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt28 : (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G032082F01AtanSeries.hi) = q11EdgeS004G032082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_376e9a7996f0d2db : q11EdgeS004G032082F01AtanPositive.lo = N3.frac (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c977c5971ba340d : q11EdgeS004G032082F01AtanPositive.hi = N3.frac (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082F01AtanPositive_exact : atanP q11EdgeS004G032082F01AtanMagnitude = q11EdgeS004G032082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082F01AtanMagnitude q11EdgeS004G032082F01AtanReduced q11EdgeS004G032082F01AtanShifted q11EdgeS004G032082F01AtanPositive
    q11EdgeS004G032082F01AtanReduced_exact q11EdgeS004G032082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F01AtanMagnitude = N3.frac (1344858265109434612069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (1344858265109434612069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956684541496934612068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082F01AtanShifted.lo = N3.frac (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7702990b51fdb7d1
  have hBridge24 : q11EdgeS004G032082F01AtanShifted.hi = N3.frac (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_740122880e6acec8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt32 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt33 : ((157079632679489661923 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (5058993443606925268202771098768659745913317058568337984708503376692157192284506845198040700526298498802377255470608265703204731266980579601694987442333544886530844581114207 : Int) * 100000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433 : Int) * 100000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F01AtanShifted.hi) = N3.frac (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (5058993443590551044907322424239526417226488575485107262927529799742901431648653050449051829221909616641495790032942004812265032008514847363809273654948164324731645328412321 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F01AtanShifted.lo) = N3.frac (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082F01AtanPositive.lo = N3.frac (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_376e9a7996f0d2db
  have hBridge46 : q11EdgeS004G032082F01AtanPositive.hi = N3.frac (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c977c5971ba340d
  have hInt47 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt48 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt49 : (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082F01AtanShifted.hi) = q11EdgeS004G032082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082F01AtanShifted.lo) = q11EdgeS004G032082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082F01AtanValue_exact : atanI q11EdgeS004G032082F01AtanArgument = q11EdgeS004G032082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082F01AtanArgument q11EdgeS004G032082F01AtanMagnitude q11EdgeS004G032082F01AtanPositive q11EdgeS004G032082F01AtanValue
    q11EdgeS004G032082F01AtanMagnitude_exact q11EdgeS004G032082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F01AtanArgument = N3.frac (1344858265109434612069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (1344858265109434612069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344858265109434612069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082F01AtanPositive.lo = N3.frac (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_376e9a7996f0d2db
  have hBridge10 : q11EdgeS004G032082F01AtanPositive.hi = N3.frac (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c977c5971ba340d
  have hInt11 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt12 : (1418147997241 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) ≤ (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2375417838410102636816502538013092190345185706864342483941575965878713310426720816836514707791512962268287811039009776367721886461043745201680540004268499234379972118315008 rfl
  have hInt13 : (23221071243158028248247740046366136904794171114730717641528105080783565828698034855178767538423502907164261115711141544321495165509249085120043439881982626228835357778038433 : Int) * 1099511627776 < ((1418147997241 : Int)+1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15628230505018677648256040794538703146846345546372513858216526558650022569798989235021470800000959902061588951662570614182973024541325916591626361737299500765620027881684991 rfl
  have hBridge14 : (rdn q11EdgeS004G032082F01AtanPositive.lo) = N3.frac (1418147997241) 1099511627776 := root129_rdn_cert (1418147997241 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1418147997243 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2375418503103896935483296186281165988009145543130458081947032898039230679668792757748858544645763566580724680468286161690044069362736359652993987949954766805027018856464383 rfl
  have hInt17 : (23221071243174402471633206962612414134906362314476707339995036313999005871044679162550400089129020339584432508687770169534084248581222719310682628224379855099601091539448159 : Int) * 1099511627776 ≤ (1418147997243 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15628229840324883349589247146270629349182385710106398260211069626489505200556917294109126963146709297749152082233294228860650841639633302140312913791613233194972981143535616 rfl
  have hBridge18 : (rup q11EdgeS004G032082F01AtanPositive.hi) = N3.frac (1418147997243) 1099511627776 := root129_rup_cert (1418147997243 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082F01AtanValue.lo = N3.frac (1418147997241) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082F01AtanValue.hi = N3.frac (1418147997243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1418147997241 : Int) * 1099511627776 = (1418147997241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082F01AtanPositive.lo) = q11EdgeS004G032082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1418147997243 : Int) * 1099511627776 = (1418147997243 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082F01AtanPositive.hi) = q11EdgeS004G032082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082F01 : EV := ⟨⟨((2244172561105 : Rat) / 1099511627776), ((561043140299 : Rat) / 274877906944)⟩, ⟨((1365084658919 : Rat) / 1099511627776), ((2730169317891 : Rat) / 2199023255552)⟩, ⟨((1418147997241 : Rat) / 1099511627776), ((1418147997243 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082F01AtU_exact : edge q11EdgeS004G032082F01U q11EdgeS004G032082Y = q11EdgeS004G032082F01 := by
  refine q11Edge082_exact q11EdgeS004G032082F01U q11EdgeS004G032082Y q11EdgeS004G032082F01LogArgument q11EdgeS004G032082F01AtanArgument q11EdgeS004G032082F01LogValue q11EdgeS004G032082F01AtanValue q11EdgeS004G032082F01
    q11EdgeS004G032082F01LogArgument_exact q11EdgeS004G032082F01AtanArgument_exact q11EdgeS004G032082F01LogValue_exact q11EdgeS004G032082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082F01U = N3.frac (1344858265109434612069) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (1344858265109434612069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344858265109434612069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082F01LogValue.lo = N3.frac (1365084658919) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G032082F01LogValue.hi = N3.frac (2730169317891) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1365084658919 : Int) * (1099511627776 : Int) = (1365084658919 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) = N3.frac (1365084658919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2730169317891 : Int) * (2199023255552 : Int) = (2730169317891 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) = N3.frac (2730169317891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082F01AtanValue.lo = N3.frac (1418147997241) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082F01AtanValue.hi = N3.frac (1418147997243) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1365084658919 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (265573031143 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) - (1 : Rat)) = N3.frac (265573031143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1344858265109434612069 : Int) * (265573031143 : Int) * (444692716759663503549430497280000 : Int) = (357158085922828828534122660664867 : Int) * 404445669809923405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) - (1 : Rat))) = N3.frac (357158085922828828534122660664867) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1418147997241 : Int) * (2779329479747896897183940608 : Int) = (3440548679516552165956953125 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.lo) = N3.frac (3440548679516552165956953125) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((357158085922828828534122660664867 : Int) * 2779329479747896897183940608 + (3440548679516552165956953125 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (907645874645477175087235160664867 : Int) * 444692716759663503549430497280000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.lo)) = N3.frac (907645874645477175087235160664867) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2730169317891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (531146062339 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) - (1 : Rat)) = N3.frac (531146062339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1344858265109434612069 : Int) * (531146062339 : Int) * (889385433519327007098860994560000 : Int) = (714316171916935145119045355769391 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) - (1 : Rat))) = N3.frac (714316171916935145119045355769391) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1418147997243 : Int) * (2779329479747896897183940608 : Int) = (3440548679521404337502109375 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.hi) = N3.frac (3440548679521404337502109375) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((714316171916935145119045355769391 : Int) * 2779329479747896897183940608 + (3440548679521404337502109375 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (1815291749363784533119720355769391 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.hi)) = N3.frac (1815291749363784533119720355769391) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2244172561105 : Int) * 444692716759663503549430497280000 ≤ (907645874645477175087235160664867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345454177897389256877465290145792 rfl
  have hInt80 : (907645874645477175087235160664867 : Int) * 1099511627776 < ((2244172561105 : Int)+1) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99238538862274246671965207134207 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.lo))) = N3.frac (2244172561105) 1099511627776 := root129_rdn_cert (2244172561105 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2244172561196 : Int)-1) * 889385433519327007098860994560000 < (1815291749363784533119720355769391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723852340411087128924769187004415 rfl
  have hInt84 : (1815291749363784533119720355769391 : Int) * 1099511627776 ≤ (2244172561196 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165533093108239878174091807555584 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.hi))) = N3.frac (2244172561196) 1099511627776 := root129_rup_cert (2244172561196 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082F01.g.lo = N3.frac (2244172561105) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2244172561105 : Int) * 1099511627776 = (2244172561105 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.lo))) = q11EdgeS004G032082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082F01.g.hi = N3.frac (561043140299) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2244172561196 : Int) * 274877906944 = (561043140299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082F01AtanValue.hi))) = q11EdgeS004G032082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082F01.l.lo = N3.frac (1365084658919) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1365084658919 : Int) * 1099511627776 = (1365084658919 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.lo) = q11EdgeS004G032082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082F01.l.hi = N3.frac (2730169317891) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2730169317891 : Int) * 2199023255552 = (2730169317891 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082F01LogValue.hi) = q11EdgeS004G032082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082F01.a.lo = N3.frac (1418147997241) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1418147997241 : Int) * 1099511627776 = (1418147997241 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082F01AtanValue.lo = q11EdgeS004G032082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082F01.a.hi = N3.frac (1418147997243) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1418147997243 : Int) * 1099511627776 = (1418147997243 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082F01AtanValue.hi = q11EdgeS004G032082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082F01_exact : edge (q11EdgeS004G032082X + frequencyEdge 1) q11EdgeS004G032082Y = q11EdgeS004G032082F01 := by
  rw [q11EdgeS004G032082F01U_exact]
  exact q11EdgeS004G032082F01AtU_exact

end Li2Lean.P0.Q11Data
end
