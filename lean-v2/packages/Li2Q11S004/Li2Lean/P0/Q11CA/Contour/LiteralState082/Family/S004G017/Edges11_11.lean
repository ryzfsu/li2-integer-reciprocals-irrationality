/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082F02U : Rat := ((1632813840673043565061 : Rat) / 354871197835153445000)
def q11EdgeS004G017082F02LogArgument : Rat := ((2735518162845745352900976378950020539933721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082F02AtanArgument : Rat := ((1632813840673043565061 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082F02U_exact : q11EdgeS004G017082X + frequencyEdge 2 = q11EdgeS004G017082F02U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 2 + (5 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (1632813840673043565061 : Int) * 354871197835153445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G017082X + frequencyEdge 2) = N3.frac (1632813840673043565061) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082F02U = N3.frac (1632813840673043565061) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1632813840673043565061 : Int) * 354871197835153445000 = (1632813840673043565061 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X + frequencyEdge 2) = q11EdgeS004G017082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082F02LogArgument_exact : q11EdgeS004G017082F02U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082F02LogArgument := by
  have hBridge1 : q11EdgeS004G017082F02U = N3.frac (1632813840673043565061) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1632813840673043565061 : Int) * (1632813840673043565061 : Int) * (125933567052956615109128606695368025000000 : Int) = (2666081038293455296362070128950020539933721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082F02U * q11EdgeS004G017082F02U) = N3.frac (2666081038293455296362070128950020539933721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02U ^ 2) = (q11EdgeS004G017082F02U * q11EdgeS004G017082F02U) := pow_two q11EdgeS004G017082F02U
  have hBridge8 : (q11EdgeS004G017082F02U ^ 2) = N3.frac (2666081038293455296362070128950020539933721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2666081038293455296362070128950020539933721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (2735518162845745352900976378950020539933721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082F02U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (2735518162845745352900976378950020539933721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082F02LogArgument = N3.frac (2735518162845745352900976378950020539933721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2735518162845745352900976378950020539933721 : Int) * 125933567052956615109128606695368025000000 = (2735518162845745352900976378950020539933721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082F02U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082F02AtanArgument_exact : q11EdgeS004G017082F02U / q11EdgeS004G017082Y = q11EdgeS004G017082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G017082F02U = N3.frac (1632813840673043565061) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1632813840673043565061 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (1632813840673043565061 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082F02U / q11EdgeS004G017082Y) = N3.frac (1632813840673043565061) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082F02AtanArgument = N3.frac (1632813840673043565061) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1632813840673043565061 : Int) * 263509249462500000000 = (1632813840673043565061 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082F02U / q11EdgeS004G017082Y) = q11EdgeS004G017082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082F02LogK : Int := 5
def q11EdgeS004G017082F02LogDown : Rat := ((746359295427 : Rat) / 1099511627776)
def q11EdgeS004G017082F02LogUp : Rat := ((186589823857 : Rat) / 274877906944)
def q11EdgeS004G017082F02LogY : Rat := ((-353152332349 : Rat) / 1845870923203)
theorem q11EdgeS004G017082F02LogK_exact : logRed q11EdgeS004G017082F02LogArgument = q11EdgeS004G017082F02LogK := by
  have hBridge1 : q11EdgeS004G017082F02LogArgument = N3.frac (2735518162845745352900976378950020539933721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38630475490376670814392688565742526383319 : Int) * 2735518162845745352900976378950020539933721 + (839127881598521005182489181518996788756564 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082F02LogArgument.num = (2735518162845745352900976378950020539933721 : Int) ∧ q11EdgeS004G017082F02LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (-38630475490376670814392688565742526383319) (839127881598521005182489181518996788756564) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2735518162845745352900976378950020539933721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2735518162845745352900976378950020539933721 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2735518162845745352900976378950020539933721 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2014937072847305841746057707125888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2735518162845745352900976378950020539933721 : Int) * 1 * (2014937072847305841746057707125888400000000 : Int) = (2735518162845745352900976378950020539933721 : Int) * 125933567052956615109128606695368025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082F02LogArgument / pow2z (4 : Int)) = N3.frac (2735518162845745352900976378950020539933721) (2014937072847305841746057707125888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (2014937072847305841746057707125888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014937072847305841746057707125888399999999 rfl
  have hInt41 : (4 : Int) * 2014937072847305841746057707125888400000000 < (2735518162845745352900976378950020539933721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146806197148012691718698308346508019801162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G017082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G017082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2735518162845745352900976378950020539933721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G017082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G017082F02LogDown_exact : rdn (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK) = q11EdgeS004G017082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogArgument = N3.frac (2735518162845745352900976378950020539933721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4029874145694611683492115414251776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2735518162845745352900976378950020539933721 : Int) * 1 * (4029874145694611683492115414251776800000000 : Int) = (2735518162845745352900976378950020539933721 : Int) * 125933567052956615109128606695368025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK) = N3.frac (2735518162845745352900976378950020539933721) (4029874145694611683492115414251776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4029874145694611683492115414251776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746359295427 : Int) * 4029874145694611683492115414251776800000000 ≤ (2735518162845745352900976378950020539933721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224595762602514668340938780295294262634496 rfl
  have hInt18 : (2735518162845745352900976378950020539933721 : Int) * 1099511627776 < ((746359295427 : Int)+1) * 4029874145694611683492115414251776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2805278383092097015151176633956482537365503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK)) = N3.frac (746359295427) 1099511627776 := root129_rdn_cert (746359295427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F02LogDown = N3.frac (746359295427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746359295427 : Int) * 1099511627776 = (746359295427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK)) = q11EdgeS004G017082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F02LogUp_exact : rup (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK) = q11EdgeS004G017082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogArgument = N3.frac (2735518162845745352900976378950020539933721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4029874145694611683492115414251776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2735518162845745352900976378950020539933721 : Int) * 1 * (4029874145694611683492115414251776800000000 : Int) = (2735518162845745352900976378950020539933721 : Int) * 125933567052956615109128606695368025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK) = N3.frac (2735518162845745352900976378950020539933721) (4029874145694611683492115414251776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4029874145694611683492115414251776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746359295428 : Int)-1) * 4029874145694611683492115414251776800000000 < (2735518162845745352900976378950020539933721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224595762602514668340938780295294262634495 rfl
  have hInt18 : (2735518162845745352900976378950020539933721 : Int) * 1099511627776 ≤ (746359295428 : Int) * 4029874145694611683492115414251776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2805278383092097015151176633956482537365504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK)) = N3.frac (746359295428) 1099511627776 := root129_rup_cert (746359295428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F02LogUp = N3.frac (186589823857) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746359295428 : Int) * 274877906944 = (186589823857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082F02LogArgument / pow2z q11EdgeS004G017082F02LogK)) = q11EdgeS004G017082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F02LogY_exact : logCoordinate q11EdgeS004G017082F02LogDown = q11EdgeS004G017082F02LogY := by
  have hBridge1 : q11EdgeS004G017082F02LogDown = N3.frac (746359295427) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((746359295427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-353152332349 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082F02LogDown - (1 : Rat)) = N3.frac (-353152332349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((746359295427 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1845870923203 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082F02LogDown + (1 : Rat)) = N3.frac (1845870923203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-353152332349 : Int) * 1099511627776 * (1845870923203 : Int) = (-353152332349 : Int) * 1099511627776 * (1845870923203 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082F02LogDown - (1 : Rat)) / (q11EdgeS004G017082F02LogDown + (1 : Rat))) = N3.frac (-353152332349) (1845870923203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082F02LogDown = ((q11EdgeS004G017082F02LogDown - (1 : Rat)) / (q11EdgeS004G017082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082F02LogDown = N3.frac (-353152332349) (1845870923203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt23 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-353152332349 : Int) * 1845870923203 = (-353152332349 : Int) * 1845870923203 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082F02LogDown = q11EdgeS004G017082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082F02LogH0 : Rat := ((1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812 : Rat) / 1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785)
def q11EdgeS004G017082F02LogH1 : Rat := ((159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427 : Rat) / 466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865)
def q11EdgeS004G017082F02LogH2 : Rat := ((28149740908980915798027587126918315080791964516753176063634416029964249419872 : Rat) / 137060152650463789077270505681591766369807054073840934775797759750695625229985)
def q11EdgeS004G017082F02LogH3 : Rat := ((1183019032376599737309348691362765890685465928879775 : Rat) / 8045231575490888216658540193491873078957058001316933)
def q11EdgeS004G017082F02LogH4 : Rat := ((38602083244981097728291508 : Rat) / 337316707047503256854141691)
def q11EdgeS004G017082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F02LogP1 : Rat := ((124716569843538551857801 : Rat) / 3407239465126295523779209)
def q11EdgeS004G017082F02LogP2 : Rat := ((15554222793538229725424321679894026908524555601 : Rat) / 11609280772714124410762684261893034745969780665681)
def q11EdgeS004G017082F02LogP3 : Rat := ((1939869313392269952223571801278146486339261280113042324745746470093401 : Rat) / 39555599610523460051160319100026483800810116615827109603404836868887626329)
def q11EdgeS004G017082F02LogP4 : Rat := ((241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201 : Rat) / 134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761)
def q11EdgeS004G017082F02LogP5 : Rat := ((30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001 : Rat) / 459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049)
def q11EdgeS004G017082F02LogP6 : Rat := ((3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801 : Rat) / 1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241)
theorem q11EdgeS004G017082F02LogH6_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 6 0 = q11EdgeS004G017082F02LogH6 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082F02LogH5_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 5 1 = q11EdgeS004G017082F02LogH5 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716569843538551857801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3407239465126295523779209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH6)) = q11EdgeS004G017082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 5 0 q11EdgeS004G017082F02LogH6 q11EdgeS004G017082F02LogH5 q11EdgeS004G017082F02LogH6_exact hBridge32
theorem q11EdgeS004G017082F02LogH4_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 4 2 = q11EdgeS004G017082F02LogH4 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH4 = N3.frac (38602083244981097728291508) (337316707047503256854141691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37479634116389250761571299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716569843538551857801 : Int) * (1 : Int) * (37479634116389250761571299 : Int) = (124716569843538551857801 : Int) * 3407239465126295523779209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH5) = N3.frac (124716569843538551857801) (37479634116389250761571299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37479634116389250761571299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337316707047503256854141691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37479634116389250761571299 + (124716569843538551857801 : Int) * 9) * (337316707047503256854141691 : Int) = (38602083244981097728291508 : Int) * 9 * 37479634116389250761571299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH5)) = N3.frac (38602083244981097728291508) (337316707047503256854141691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337316707047503256854141691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337316707047503256854141691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38602083244981097728291508 : Int) * 337316707047503256854141691 = (38602083244981097728291508 : Int) * 337316707047503256854141691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH5)) = q11EdgeS004G017082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 4 1 q11EdgeS004G017082F02LogH5 q11EdgeS004G017082F02LogH4 q11EdgeS004G017082F02LogH5_exact hBridge32
theorem q11EdgeS004G017082F02LogH3_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 3 3 = q11EdgeS004G017082F02LogH3 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH3 = N3.frac (1183019032376599737309348691362765890685465928879775) (8045231575490888216658540193491873078957058001316933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F02LogH4 = N3.frac (38602083244981097728291508) (337316707047503256854141691) := rfl
  have hInt19 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337316707047503256854141691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1149318796498698316665505741927410439851008285902419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716569843538551857801 : Int) * (38602083244981097728291508 : Int) * (1149318796498698316665505741927410439851008285902419 : Int) = (4814319411128774377691849919336492976351091853908 : Int) * 3407239465126295523779209 * 337316707047503256854141691 := rfl
  have hBridge23 : ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH4) = N3.frac (4814319411128774377691849919336492976351091853908) (1149318796498698316665505741927410439851008285902419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1149318796498698316665505741927410439851008285902419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8045231575490888216658540193491873078957058001316933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1149318796498698316665505741927410439851008285902419 + (4814319411128774377691849919336492976351091853908 : Int) * 7) * (8045231575490888216658540193491873078957058001316933 : Int) = (1183019032376599737309348691362765890685465928879775 : Int) * 7 * 1149318796498698316665505741927410439851008285902419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH4)) = N3.frac (1183019032376599737309348691362765890685465928879775) (8045231575490888216658540193491873078957058001316933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8045231575490888216658540193491873078957058001316933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8045231575490888216658540193491873078957058001316933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1183019032376599737309348691362765890685465928879775 : Int) * 8045231575490888216658540193491873078957058001316933 = (1183019032376599737309348691362765890685465928879775 : Int) * 8045231575490888216658540193491873078957058001316933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH4)) = q11EdgeS004G017082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 3 2 q11EdgeS004G017082F02LogH4 q11EdgeS004G017082F02LogH3 q11EdgeS004G017082F02LogH4_exact hBridge32
theorem q11EdgeS004G017082F02LogH2_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 2 4 = q11EdgeS004G017082F02LogH2 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH2 = N3.frac (28149740908980915798027587126918315080791964516753176063634416029964249419872) (137060152650463789077270505681591766369807054073840934775797759750695625229985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F02LogH3 = N3.frac (1183019032376599737309348691362765890685465928879775) (8045231575490888216658540193491873078957058001316933) := rfl
  have hInt19 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8045231575490888216658540193491873078957058001316933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27412030530092757815454101136318353273961410814768186955159551950139125045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716569843538551857801 : Int) * (1183019032376599737309348691362765890685465928879775 : Int) * (27412030530092757815454101136318353273961410814768186955159551950139125045997 : Int) = (147542075777631596514697198119992361366110740396997821694972815965024874775 : Int) * 3407239465126295523779209 * 8045231575490888216658540193491873078957058001316933 := rfl
  have hBridge23 : ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH3) = N3.frac (147542075777631596514697198119992361366110740396997821694972815965024874775) (27412030530092757815454101136318353273961410814768186955159551950139125045997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27412030530092757815454101136318353273961410814768186955159551950139125045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137060152650463789077270505681591766369807054073840934775797759750695625229985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27412030530092757815454101136318353273961410814768186955159551950139125045997 + (147542075777631596514697198119992361366110740396997821694972815965024874775 : Int) * 5) * (137060152650463789077270505681591766369807054073840934775797759750695625229985 : Int) = (28149740908980915798027587126918315080791964516753176063634416029964249419872 : Int) * 5 * 27412030530092757815454101136318353273961410814768186955159551950139125045997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH3)) = N3.frac (28149740908980915798027587126918315080791964516753176063634416029964249419872) (137060152650463789077270505681591766369807054073840934775797759750695625229985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137060152650463789077270505681591766369807054073840934775797759750695625229985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137060152650463789077270505681591766369807054073840934775797759750695625229985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28149740908980915798027587126918315080791964516753176063634416029964249419872 : Int) * 137060152650463789077270505681591766369807054073840934775797759750695625229985 = (28149740908980915798027587126918315080791964516753176063634416029964249419872 : Int) * 137060152650463789077270505681591766369807054073840934775797759750695625229985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH3)) = q11EdgeS004G017082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 2 3 q11EdgeS004G017082F02LogH3 q11EdgeS004G017082F02LogH2 q11EdgeS004G017082F02LogH3_exact hBridge32
theorem q11EdgeS004G017082F02LogH1_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 1 5 = q11EdgeS004G017082F02LogH1 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH1 = N3.frac (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427) (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F02LogH2 = N3.frac (28149740908980915798027587126918315080791964516753176063634416029964249419872) (137060152650463789077270505681591766369807054073840934775797759750695625229985) := rfl
  have hInt19 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137060152650463789077270505681591766369807054073840934775797759750695625229985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716569843538551857801 : Int) * (28149740908980915798027587126918315080791964516753176063634416029964249419872 : Int) * (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) = (3510739128152432786341958134203757855668122480969558414033227353377192652515557501528780602087621472 : Int) * 3407239465126295523779209 * 137060152650463789077270505681591766369807054073840934775797759750695625229985 := rfl
  have hBridge23 : ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH2) = N3.frac (3510739128152432786341958134203757855668122480969558414033227353377192652515557501528780602087621472) (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 + (3510739128152432786341958134203757855668122480969558414033227353377192652515557501528780602087621472 : Int) * 3) * (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) = (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427 : Int) * 3 * 466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH2)) = N3.frac (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427) (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427 : Int) * 466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 = (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427 : Int) * 466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH2)) = q11EdgeS004G017082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 1 4 q11EdgeS004G017082F02LogH2 q11EdgeS004G017082F02LogH1 q11EdgeS004G017082F02LogH2_exact hBridge32
theorem q11EdgeS004G017082F02LogH0_exact : hsum (q11EdgeS004G017082F02LogY ^ 2) 0 6 = q11EdgeS004G017082F02LogH0 := by
  have hBridge1 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt2 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge6 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge8 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F02LogH0 = N3.frac (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812) (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F02LogH1 = N3.frac (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427) (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865) := rfl
  have hInt19 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716569843538551857801 : Int) * (159176326197117318274928846920709422837304241195501521442428247405144020066552772014141360034416415427 : Int) * (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) = (19851925403600657316091419329929826155387108420708799972049858562636469466008703068677724331437325988437515941788061846696027 : Int) * 3407239465126295523779209 * 466996761206894656465760666359516994944908356143595889085185060155300482242111643537837738296986381865 := rfl
  have hBridge23 : ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH1) = N3.frac (19851925403600657316091419329929826155387108420708799972049858562636469466008703068677724331437325988437515941788061846696027) (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 + (19851925403600657316091419329929826155387108420708799972049858562636469466008703068677724331437325988437515941788061846696027 : Int) * 1) * (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) = (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812 : Int) * 1 * 1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH1)) = N3.frac (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812) (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812 : Int) * 1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 = (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812 : Int) * 1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F02LogY ^ 2) * q11EdgeS004G017082F02LogH1)) = q11EdgeS004G017082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 0 5 q11EdgeS004G017082F02LogH1 q11EdgeS004G017082F02LogH0 q11EdgeS004G017082F02LogH1_exact hBridge32
theorem q11EdgeS004G017082F02LogP0_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F02LogP0 := by
  have hBridge1 : q11EdgeS004G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082F02LogP1_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F02LogP1 := by
  have hBridge1 : q11EdgeS004G017082F02LogP1 = N3.frac (124716569843538551857801) (3407239465126295523779209) := rfl
  have hBridge2 : q11EdgeS004G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt4 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge8 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge10 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124716569843538551857801 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1 * 3407239465126295523779209 := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogP0 * (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124716569843538551857801 : Int) * 3407239465126295523779209 = (124716569843538551857801 : Int) * 3407239465126295523779209 := rfl
  have hBridge19 : (q11EdgeS004G017082F02LogP0 * (q11EdgeS004G017082F02LogY ^ 2)) = q11EdgeS004G017082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 0 q11EdgeS004G017082F02LogP0 q11EdgeS004G017082F02LogP1 q11EdgeS004G017082F02LogP0_exact hBridge19
theorem q11EdgeS004G017082F02LogP2_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F02LogP2 := by
  have hBridge1 : q11EdgeS004G017082F02LogP2 = N3.frac (15554222793538229725424321679894026908524555601) (11609280772714124410762684261893034745969780665681) := rfl
  have hBridge2 : q11EdgeS004G017082F02LogP1 = N3.frac (124716569843538551857801) (3407239465126295523779209) := rfl
  have hBridge3 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt4 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge8 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge10 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge9.trans hBridge8
  have hInt11 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11609280772714124410762684261893034745969780665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124716569843538551857801 : Int) * (124716569843538551857801 : Int) * (11609280772714124410762684261893034745969780665681 : Int) = (15554222793538229725424321679894026908524555601 : Int) * 3407239465126295523779209 * 3407239465126295523779209 := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogP1 * (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (15554222793538229725424321679894026908524555601) (11609280772714124410762684261893034745969780665681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11609280772714124410762684261893034745969780665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11609280772714124410762684261893034745969780665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15554222793538229725424321679894026908524555601 : Int) * 11609280772714124410762684261893034745969780665681 = (15554222793538229725424321679894026908524555601 : Int) * 11609280772714124410762684261893034745969780665681 := rfl
  have hBridge19 : (q11EdgeS004G017082F02LogP1 * (q11EdgeS004G017082F02LogY ^ 2)) = q11EdgeS004G017082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 1 q11EdgeS004G017082F02LogP1 q11EdgeS004G017082F02LogP2 q11EdgeS004G017082F02LogP1_exact hBridge19
theorem q11EdgeS004G017082F02LogP3_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F02LogP3 := by
  have hBridge1 : q11EdgeS004G017082F02LogP3 = N3.frac (1939869313392269952223571801278146486339261280113042324745746470093401) (39555599610523460051160319100026483800810116615827109603404836868887626329) := rfl
  have hBridge2 : q11EdgeS004G017082F02LogP2 = N3.frac (15554222793538229725424321679894026908524555601) (11609280772714124410762684261893034745969780665681) := rfl
  have hBridge3 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt4 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge8 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge10 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge9.trans hBridge8
  have hInt11 : (11609280772714124410762684261893034745969780665681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39555599610523460051160319100026483800810116615827109603404836868887626329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15554222793538229725424321679894026908524555601 : Int) * (124716569843538551857801 : Int) * (39555599610523460051160319100026483800810116615827109603404836868887626329 : Int) = (1939869313392269952223571801278146486339261280113042324745746470093401 : Int) * 11609280772714124410762684261893034745969780665681 * 3407239465126295523779209 := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogP2 * (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (1939869313392269952223571801278146486339261280113042324745746470093401) (39555599610523460051160319100026483800810116615827109603404836868887626329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39555599610523460051160319100026483800810116615827109603404836868887626329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39555599610523460051160319100026483800810116615827109603404836868887626329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1939869313392269952223571801278146486339261280113042324745746470093401 : Int) * 39555599610523460051160319100026483800810116615827109603404836868887626329 = (1939869313392269952223571801278146486339261280113042324745746470093401 : Int) * 39555599610523460051160319100026483800810116615827109603404836868887626329 := rfl
  have hBridge19 : (q11EdgeS004G017082F02LogP2 * (q11EdgeS004G017082F02LogY ^ 2)) = q11EdgeS004G017082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 2 q11EdgeS004G017082F02LogP2 q11EdgeS004G017082F02LogP3 q11EdgeS004G017082F02LogP2_exact hBridge19
theorem q11EdgeS004G017082F02LogP4_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F02LogP4 := by
  have hBridge1 : q11EdgeS004G017082F02LogP4 = N3.frac (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201) (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761) := rfl
  have hBridge2 : q11EdgeS004G017082F02LogP3 = N3.frac (1939869313392269952223571801278146486339261280113042324745746470093401) (39555599610523460051160319100026483800810116615827109603404836868887626329) := rfl
  have hBridge3 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt4 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge8 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge10 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge9.trans hBridge8
  have hInt11 : (39555599610523460051160319100026483800810116615827109603404836868887626329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1939869313392269952223571801278146486339261280113042324745746470093401 : Int) * (124716569843538551857801 : Int) * (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 : Int) = (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201 : Int) * 39555599610523460051160319100026483800810116615827109603404836868887626329 * 3407239465126295523779209 := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogP3 * (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201) (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201 : Int) * 134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 = (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201 : Int) * 134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 := rfl
  have hBridge19 : (q11EdgeS004G017082F02LogP3 * (q11EdgeS004G017082F02LogY ^ 2)) = q11EdgeS004G017082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 3 q11EdgeS004G017082F02LogP3 q11EdgeS004G017082F02LogP4 q11EdgeS004G017082F02LogP3_exact hBridge19
theorem q11EdgeS004G017082F02LogP5_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F02LogP5 := by
  have hBridge1 : q11EdgeS004G017082F02LogP5 = N3.frac (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001) (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049) := rfl
  have hBridge2 : q11EdgeS004G017082F02LogP4 = N3.frac (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201) (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761) := rfl
  have hBridge3 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt4 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge8 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge10 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge9.trans hBridge8
  have hInt11 : (134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241933846711024210975419922977273787037597786610803659659338801253856322266347381994540471201 : Int) * (124716569843538551857801 : Int) * (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 : Int) = (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001 : Int) * 134775400059709857565876094187450792191892743475785249375233783594603313778387198712218683491193761 * 3407239465126295523779209 := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogP4 * (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001) (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001 : Int) * 459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 = (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001 : Int) * 459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 := rfl
  have hBridge19 : (q11EdgeS004G017082F02LogP4 * (q11EdgeS004G017082F02LogY ^ 2)) = q11EdgeS004G017082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 4 q11EdgeS004G017082F02LogP4 q11EdgeS004G017082F02LogP5 q11EdgeS004G017082F02LogP4_exact hBridge19
theorem q11EdgeS004G017082F02LogP6_exact : (q11EdgeS004G017082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F02LogP6 := by
  have hBridge1 : q11EdgeS004G017082F02LogP6 = N3.frac (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801) (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241) := rfl
  have hBridge2 : q11EdgeS004G017082F02LogP5 = N3.frac (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001) (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049) := rfl
  have hBridge3 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hInt4 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge8 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge10 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge9.trans hBridge8
  have hInt11 : (459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30173159490851400768791090422657149336673191545899821998479383068023654619212577945594378066545238979047580487689001 : Int) * (124716569843538551857801 : Int) * (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 : Int) = (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801 : Int) * 459212062011628312891075357810203733574380911930165528266394829721355694052274914275210446985347258284218855084321602315049 * 3407239465126295523779209 := rfl
  have hBridge15 : (q11EdgeS004G017082F02LogP5 * (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801) (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801 : Int) * 1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 = (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801 : Int) * 1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 := rfl
  have hBridge19 : (q11EdgeS004G017082F02LogP5 * (q11EdgeS004G017082F02LogY ^ 2)) = q11EdgeS004G017082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02LogY ^ 2) 5 q11EdgeS004G017082F02LogP5 q11EdgeS004G017082F02LogP6 q11EdgeS004G017082F02LogP5_exact hBridge19
def q11EdgeS004G017082F02LogPositive : QI := ⟨((423081303275 : Rat) / 137438953472), ((3384650428303 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F02LogPositive_exact : logPos q11EdgeS004G017082F02LogArgument q11EdgeS004G017082F02LogK = q11EdgeS004G017082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082F02LogArgument q11EdgeS004G017082F02LogK q11EdgeS004G017082F02LogDown q11EdgeS004G017082F02LogUp q11EdgeS004G017082F02LogY q11EdgeS004G017082F02LogH0 q11EdgeS004G017082F02LogP6 q11EdgeS004G017082F02LogPositive
    q11EdgeS004G017082F02LogDown_exact q11EdgeS004G017082F02LogUp_exact q11EdgeS004G017082F02LogY_exact q11EdgeS004G017082F02LogH0_exact q11EdgeS004G017082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F02LogDown = N3.frac (746359295427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082F02LogUp = N3.frac (186589823857) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G017082F02LogY = N3.frac (-353152332349) (1845870923203) := rfl
  have hBridge7 : q11EdgeS004G017082F02LogH0 = N3.frac (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812) (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785) := rfl
  have hBridge8 : q11EdgeS004G017082F02LogP6 = N3.frac (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801) (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (746359295427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746359295426 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1845870923203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845870923202 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-353152332349 : Int) * 1 < (0 : Int) * 1845870923203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353152332348 rfl
  have hBridge16 : q11EdgeS004G017082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082F02LogY) = N3.frac (353152332349) (1845870923203) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-353152332349) (1845870923203))
  have hInt18 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-353152332349 : Int) * (1611021720273892761483667534142285762990616968258732355415107943547133949357141281032281923135665575943255848808962413868340812 : Int) * (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) = (-568936077979623487811465543352837806426193407743066632600995790335267378429794092575660035517071441690831188683720790192281581168624527388 : Int) * 1845870923203 * 1591169794870292104167576114812355936835229859838023555443058084984497479891132577963604198804228249954818332867174352021644785 := rfl
  have hBridge22 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0) = N3.frac (-568936077979623487811465543352837806426193407743066632600995790335267378429794092575660035517071441690831188683720790192281581168624527388) (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-568936077979623487811465543352837806426193407743066632600995790335267378429794092575660035517071441690831188683720790192281581168624527388 : Int) * (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) = (-1137872155959246975622931086705675612852386815486133265201991580670534756859588185151320071034142883381662377367441580384563162337249054776 : Int) * 1 * 2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) = N3.frac (-1137872155959246975622931086705675612852386815486133265201991580670534756859588185151320071034142883381662377367441580384563162337249054776) (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2888133560747200547145002329834595146912024471204472259434282339011898074884045230636870523903069198838599155565831837784701825153235046248252440865590265739923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353152332349 : Int) * (3763092953040996854614841820520704396298461800778072332682458094500240021641415529368393215364782971060432690371006889864615832097663746801 : Int) * (2888133560747200547145002329834595146912024471204472259434282339011898074884045230636870523903069198838599155565831837784701825153235046248252440865590265739923 : Int) = (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * 1845870923203 * 1564645460548043704491329406906127031131569909823409449600030467971726043536460671469696804793712408170089332247043420889593811924761275643934016241 := rfl
  have hBridge32 : ((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) = N3.frac (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549) (2888133560747200547145002329834595146912024471204472259434282339011898074884045230636870523903069198838599155565831837784701825153235046248252440865590265739923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1845870923203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-353152332349 : Int) * (-353152332349 : Int) * (3407239465126295523779209 : Int) = (124716569843538551857801 : Int) * 1845870923203 * 1845870923203 := rfl
  have hBridge37 : (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) = N3.frac (124716569843538551857801) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082F02LogY ^ 2) = (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogY) := pow_two q11EdgeS004G017082F02LogY
  have hBridge39 : (q11EdgeS004G017082F02LogY ^ 2) = N3.frac (124716569843538551857801) (3407239465126295523779209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3407239465126295523779209 - (124716569843538551857801 : Int) * 1) * (3407239465126295523779209 : Int) = (3282522895282756971921408 : Int) * 1 * 3407239465126295523779209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2)) = N3.frac (3282522895282756971921408) (3407239465126295523779209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2888133560747200547145002329834595146912024471204472259434282339011898074884045230636870523903069198838599155565831837784701825153235046248252440865590265739923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3407239465126295523779209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2782418035133844653381743705429113786302161548536205116112491541520516707557452906948069422610157980295266838214828812244297430135673675395072872780893704421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3282522895282756971921408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * 3407239465126295523779209 * (2782418035133844653381743705429113786302161548536205116112491541520516707557452906948069422610157980295266838214828812244297430135673675395072872780893704421376 : Int) = (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * 2888133560747200547145002329834595146912024471204472259434282339011898074884045230636870523903069198838599155565831837784701825153235046248252440865590265739923 * (3282522895282756971921408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))) = N3.frac (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549) (2782418035133844653381743705429113786302161548536205116112491541520516707557452906948069422610157980295266838214828812244297430135673675395072872780893704421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2782418035133844653381743705429113786302161548536205116112491541520516707557452906948069422610157980295266838214828812244297430135673675395072872780893704421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * (1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 : Int) = (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * 1 * 2782418035133844653381743705429113786302161548536205116112491541520516707557452906948069422610157980295266838214828812244297430135673675395072872780893704421376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2)))) = N3.frac (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549) (1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G017082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G017082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((186589823857 : Int) * 1099511627776 - (746359295427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082F02LogUp - q11EdgeS004G017082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746359295427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (746359295427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (746359295427 : Int) = (1 : Int) * 1099511627776 * (746359295427 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082F02LogUp - q11EdgeS004G017082F02LogDown) / q11EdgeS004G017082F02LogDown) = N3.frac (1) (746359295427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (178538490587755031925328554431701467954388699364406494950551540580899822068269894862501121284151803735612955452118182119009085100372394171183842670107346033704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1137872155959246975622931086705675612852386815486133265201991580670534756859588185151320071034142883381662377367441580384563162337249054776 : Int) * 1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 - (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * 2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355) * (178538490587755031925328554431701467954388699364406494950551540580899822068269894862501121284151803735612955452118182119009085100372394171183842670107346033704960 : Int) = (-69168359500936470156615199681991934599545694048960030462098755578855908585694608232427299760684223107844239329538577456897889378015376933841639005691705738672207 : Int) * 2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 * 1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) = N3.frac (-69168359500936470156615199681991934599545694048960030462098755578855908585694608232427299760684223107844239329538577456897889378015376933841639005691705738672207) (178538490587755031925328554431701467954388699364406494950551540580899822068269894862501121284151803735612955452118182119009085100372394171183842670107346033704960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (178538490587755031925328554431701467954388699364406494950551540580899822068269894862501121284151803735612955452118182119009085100372394171183842670107346033704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3405351459269619596964427078851727828109525668419008158694296657197948876729391000032446313555751871788272007982600824718648626334617503570248464014193459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-69168359500936470156615199681991934599545694048960030462098755578855908585694608232427299760684223107844239329538577456897889378015376933841639005691705738672207 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 178538490587755031925328554431701467954388699364406494950551540580899822068269894862501121284151803735612955452118182119009085100372394171183842670107346033704960) * (3405351459269619596964427078851727828109525668419008158694296657197948876729391000032446313555751871788272007982600824718648626334617503570248464014193459200000000000000000000 : Int) = (10482767054762214587548546951698188671606079277611488205426223252695667487846575378861552351900120340123039617379196193116011282995239778213338352519880304519333067651787904557 : Int) * 178538490587755031925328554431701467954388699364406494950551540580899822068269894862501121284151803735612955452118182119009085100372394171183842670107346033704960 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogK : Rat) * L2.lo)) = N3.frac (10482767054762214587548546951698188671606079277611488205426223252695667487846575378861552351900120340123039617379196193116011282995239778213338352519880304519333067651787904557) (3405351459269619596964427078851727828109525668419008158694296657197948876729391000032446313555751871788272007982600824718648626334617503570248464014193459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1137872155959246975622931086705675612852386815486133265201991580670534756859588185151320071034142883381662377367441580384563162337249054776 : Int) * 1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 + (1328945053212513971423204252988592007197179787265858827223037135671214013182980129530316570848620569066189574433646037283237649952161329336715337565549 : Int) * 2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355) * (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 : Int) = (-207505077479521719496209841050108528997421236605051655191584969774829131290249034546387199543708909770094879807649760056786219425953140338360693427804307290543891 : Int) * 2937094058229954219958085166867455376237483695473924832328538083027887595149671819618947456180047948404033559127680479140156768726480446355 * 1391209017566922326690871852714556893151080774268102558056245770760258353778726453474034711305078990147633419107414406122148715067836837697536436390446852210688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) = N3.frac (-207505077479521719496209841050108528997421236605051655191584969774829131290249034546387199543708909770094879807649760056786219425953140338360693427804307290543891) (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746359295427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-207505077479521719496209841050108528997421236605051655191584969774829131290249034546387199543708909770094879807649760056786219425953140338360693427804307290543891 : Int) * 746359295427 + (1 : Int) * 535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880) * (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 : Int) = (-207505077478804081925344144451506734648906908506481451145283459780127571562229390251154805378210815376851248929720104901248306824566781809109520786451591491442451 : Int) * 535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 * 746359295427 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogUp - q11EdgeS004G017082F02LogDown) / q11EdgeS004G017082F02LogDown)) = N3.frac (-207505077478804081925344144451506734648906908506481451145283459780127571562229390251154805378210815376851248929720104901248306824566781809109520786451591491442451) (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10216054377808858790893281236555183484328577005257024476082889971593846630188173000097338940667255615364816023947802474155945879003852510710745392042580377600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-207505077478804081925344144451506734648906908506481451145283459780127571562229390251154805378210815376851248929720104901248306824566781809109520786451591491442451 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880) * (10216054377808858790893281236555183484328577005257024476082889971593846630188173000097338940667255615364816023947802474155945879003852510710745392042580377600000000000000000000 : Int) = (31448301183817995396617418426835391565443277924480166258512110871499978759375463509075360471282367520033787619650060818374667219218513556979655341280212653463202595748096146809 : Int) * 535615471763265095775985663295104403863166098093219484851654621742699466204809684587503363852455411206838866356354546357027255301117182513551528010322038101114880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogUp - q11EdgeS004G017082F02LogDown) / q11EdgeS004G017082F02LogDown)) + ((q11EdgeS004G017082F02LogK : Rat) * L2.hi)) = N3.frac (31448301183817995396617418426835391565443277924480166258512110871499978759375463509075360471282367520033787619650060818374667219218513556979655341280212653463202595748096146809) (10216054377808858790893281236555183484328577005257024476082889971593846630188173000097338940667255615364816023947802474155945879003852510710745392042580377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3405351459269619596964427078851727828109525668419008158694296657197948876729391000032446313555751871788272007982600824718648626334617503570248464014193459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3384650426200 : Int) * 3405351459269619596964427078851727828109525668419008158694296657197948876729391000032446313555751871788272007982600824718648626334617503570248464014193459200000000000000000000 ≤ (10482767054762214587548546951698188671606079277611488205426223252695667487846575378861552351900120340123039617379196193116011282995239778213338352519880304519333067651787904557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517984196594981610916673771056944889673745560083388153121776117084281432885699174848071429347445845696541763002443162970600129751387608648450492202159435720848896175198175232 rfl
  have hInt115 : (10482767054762214587548546951698188671606079277611488205426223252695667487846575378861552351900120340123039617379196193116011282995239778213338352519880304519333067651787904557 : Int) * 1099511627776 < ((3384650426200 : Int)+1) * 3405351459269619596964427078851727828109525668419008158694296657197948876729391000032446313555751871788272007982600824718648626334617503570248464014193459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2887367262674637986047753307794782938435780108335620005572520540113667443843691825184374884208306026091730244980157661748048496583229894921797971812034023479151103824801824767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogK : Rat) * L2.lo))) = N3.frac (3384650426200) 1099511627776 := root129_rdn_cert (3384650426200 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10216054377808858790893281236555183484328577005257024476082889971593846630188173000097338940667255615364816023947802474155945879003852510710745392042580377600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3384650428303 : Int)-1) * 10216054377808858790893281236555183484328577005257024476082889971593846630188173000097338940667255615364816023947802474155945879003852510710745392042580377600000000000000000000 < (31448301183817995396617418426835391565443277924480166258512110871499978759375463509075360471282367520033787619650060818374667219218513556979655341280212653463202595748096146809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355878169310264324036581235964476000978002955711942523674002016241756383608007213752729867982988763752400864911539534934002184662136795866844683657202933857690830917058166783 rfl
  have hInt119 : (31448301183817995396617418426835391565443277924480166258512110871499978759375463509075360471282367520033787619650060818374667219218513556979655341280212653463202595748096146809 : Int) * 1099511627776 ≤ (3384650428303 : Int) * 10216054377808858790893281236555183484328577005257024476082889971593846630188173000097338940667255615364816023947802474155945879003852510710745392042580377600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7860176208498594466856700000590707483350574049545081952408887955352090246580165786344609072684266851612415159036262939221943694341715714843900708385377443742309169082941833216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogUp - q11EdgeS004G017082F02LogDown) / q11EdgeS004G017082F02LogDown)) + ((q11EdgeS004G017082F02LogK : Rat) * L2.hi))) = N3.frac (3384650428303) 1099511627776 := root129_rup_cert (3384650428303 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082F02LogPositive.lo = N3.frac (423081303275) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G017082F02LogPositive.hi = N3.frac (3384650428303) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3384650426200 : Int) * 137438953472 = (423081303275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogK : Rat) * L2.lo))) = q11EdgeS004G017082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3384650428303 : Int) * 1099511627776 = (3384650428303 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082F02LogY * q11EdgeS004G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F02LogY) * q11EdgeS004G017082F02LogP6) / ((1 : Rat) - (q11EdgeS004G017082F02LogY ^ 2))))) + ((q11EdgeS004G017082F02LogUp - q11EdgeS004G017082F02LogDown) / q11EdgeS004G017082F02LogDown)) + ((q11EdgeS004G017082F02LogK : Rat) * L2.hi))) = q11EdgeS004G017082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082F02LogValue : QI := ⟨((423081303275 : Rat) / 137438953472), ((3384650428303 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F02LogValue_exact : logI q11EdgeS004G017082F02LogArgument = q11EdgeS004G017082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082F02LogArgument q11EdgeS004G017082F02LogK q11EdgeS004G017082F02LogPositive q11EdgeS004G017082F02LogValue q11EdgeS004G017082F02LogK_exact q11EdgeS004G017082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F02LogArgument = N3.frac (2735518162845745352900976378950020539933721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (2735518162845745352900976378950020539933721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2735518162845745352900976378950020539933720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F02LogPositive.lo = N3.frac (423081303275) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G017082F02LogPositive.hi = N3.frac (3384650428303) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082F02LogValue.lo = N3.frac (423081303275) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G017082F02LogValue.hi = N3.frac (3384650428303) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (423081303275 : Int) * 137438953472 = (423081303275 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G017082F02LogPositive.lo = q11EdgeS004G017082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3384650428303 : Int) * 1099511627776 = (3384650428303 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082F02LogPositive.hi = q11EdgeS004G017082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082F02AtanMagnitude : Rat := ((1632813840673043565061 : Rat) / 263509249462500000000)
def q11EdgeS004G017082F02AtanReduced : Rat := ((263509249462500000000 : Rat) / 1632813840673043565061)
def q11EdgeS004G017082F02AtanRatio : Rat := ((-578776842823043565061 : Rat) / 6794764612154674260244)
def q11EdgeS004G017082F02AtanDown : Rat := ((-93656205167 : Rat) / 1099511627776)
def q11EdgeS004G017082F02AtanUp : Rat := ((-46828102583 : Rat) / 549755813888)
def q11EdgeS004G017082F02AtanIndex : Nat := 1
theorem q11EdgeS004G017082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082F02AtanArgument = q11EdgeS004G017082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082F02AtanArgument = N3.frac (1632813840673043565061) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (1632813840673043565061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1632813840673043565061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082F02AtanMagnitude = N3.frac (1632813840673043565061) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1632813840673043565061 : Int) * 263509249462500000000 = (1632813840673043565061 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082F02AtanArgument = q11EdgeS004G017082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082F02AtanMagnitude = q11EdgeS004G017082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G017082F02AtanMagnitude = N3.frac (1632813840673043565061) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (1632813840673043565061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369304591210543565060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (1632813840673043565061 : Int) = (263509249462500000000 : Int) * 1 * (1632813840673043565061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082F02AtanMagnitude) = N3.frac (263509249462500000000) (1632813840673043565061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082F02AtanReduced = N3.frac (263509249462500000000) (1632813840673043565061) := rfl
  have hInt14 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 1632813840673043565061 = (263509249462500000000 : Int) * 1632813840673043565061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082F02AtanMagnitude) = q11EdgeS004G017082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082F02AtanIndex_exact : atIdx q11EdgeS004G017082F02AtanReduced = q11EdgeS004G017082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G017082F02AtanReduced = N3.frac (263509249462500000000) (1632813840673043565061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1632813840673043565061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632813840673043565060 rfl
  have hInt12 : (1 : Int) * 1632813840673043565061 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475260155026956434939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1632813840673043565061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632813840673043565060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263509249462500000000 : Int) * 8 < (3 : Int) * 1632813840673043565061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790367526319130695182 rfl
  have hBridge25 : q11EdgeS004G017082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G017082F02AtanIndex]
theorem q11EdgeS004G017082F02AtanRatio_exact : (q11EdgeS004G017082F02AtanReduced - (q11EdgeS004G017082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082F02AtanReduced * ((q11EdgeS004G017082F02AtanIndex : Rat) / 4)) = q11EdgeS004G017082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G017082F02AtanReduced = N3.frac (263509249462500000000) (1632813840673043565061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G017082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G017082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6531255362692174260244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 4 - (1 : Int) * 1632813840673043565061) * (6531255362692174260244 : Int) = (-578776842823043565061 : Int) * 1632813840673043565061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082F02AtanReduced - ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-578776842823043565061) (6531255362692174260244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (1 : Int) * (1632813840673043565061 : Int) = (65877312365625000000 : Int) * 1632813840673043565061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082F02AtanReduced * ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (65877312365625000000) (1632813840673043565061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1632813840673043565061 + (65877312365625000000 : Int) * 1) * (1632813840673043565061 : Int) = (1698691153038668565061 : Int) * 1 * 1632813840673043565061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082F02AtanReduced * ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1698691153038668565061) (1632813840673043565061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6531255362692174260244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1632813840673043565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6794764612154674260244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1698691153038668565061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-578776842823043565061 : Int) * 1632813840673043565061 * (6794764612154674260244 : Int) = (-578776842823043565061 : Int) * 6531255362692174260244 * (1698691153038668565061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F02AtanReduced - ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F02AtanReduced * ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-578776842823043565061) (6794764612154674260244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082F02AtanRatio = N3.frac (-578776842823043565061) (6794764612154674260244) := rfl
  have hInt35 : (6794764612154674260244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6794764612154674260244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-578776842823043565061 : Int) * 6794764612154674260244 = (-578776842823043565061 : Int) * 6794764612154674260244 := rfl
  have hBridge38 : ((q11EdgeS004G017082F02AtanReduced - ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F02AtanReduced * ((q11EdgeS004G017082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082F02AtanDown_exact : rdn q11EdgeS004G017082F02AtanRatio = q11EdgeS004G017082F02AtanDown := by
  have hBridge1 : q11EdgeS004G017082F02AtanRatio = N3.frac (-578776842823043565061) (6794764612154674260244) := rfl
  have hInt2 : 0 < (6794764612154674260244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-93656205167 : Int) * 6794764612154674260244 ≤ (-578776842823043565061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6010621112683744746412 rfl
  have hInt4 : (-578776842823043565061 : Int) * 1099511627776 < ((-93656205167 : Int)+1) * 6794764612154674260244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784143499470929513831 rfl
  have hBridge5 : (rdn q11EdgeS004G017082F02AtanRatio) = N3.frac (-93656205167) 1099511627776 := root129_rdn_cert (-93656205167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93656205167 : Int) * 1099511627776 = (-93656205167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082F02AtanRatio) = q11EdgeS004G017082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082F02AtanUp_exact : rup q11EdgeS004G017082F02AtanRatio = q11EdgeS004G017082F02AtanUp := by
  have hBridge1 : q11EdgeS004G017082F02AtanRatio = N3.frac (-578776842823043565061) (6794764612154674260244) := rfl
  have hInt2 : 0 < (6794764612154674260244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-93656205166 : Int)-1) * 6794764612154674260244 < (-578776842823043565061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6010621112683744746411 rfl
  have hInt4 : (-578776842823043565061 : Int) * 1099511627776 ≤ (-93656205166 : Int) * 6794764612154674260244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784143499470929513832 rfl
  have hBridge5 : (rup q11EdgeS004G017082F02AtanRatio) = N3.frac (-93656205166) 1099511627776 := root129_rup_cert (-93656205166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F02AtanUp = N3.frac (-46828102583) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93656205166 : Int) * 549755813888 = (-46828102583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082F02AtanRatio) = q11EdgeS004G017082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082F02AtanH0 : Rat := ((1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G017082F02AtanH1 : Rat := ((350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G017082F02AtanH2 : Rat := ((174016420217046014595754781275885793876169489552650559101324839811360982259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G017082F02AtanH3 : Rat := ((143876995519700369169332239021829748408190812293119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G017082F02AtanH4 : Rat := ((13219240652864372144286935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F02AtanP1 : Rat := ((8771484766283197497889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082F02AtanP2 : Rat := ((76938945005138199833085562140758590159456321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082F02AtanP3 : Rat := ((674868784046470428276248263533593829904022489651447133639785206369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082F02AtanP4 : Rat := ((5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082F02AtanP5 : Rat := ((51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082F02AtanP6 : Rat := ((455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082F02AtanH6_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 6 0 = q11EdgeS004G017082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082F02AtanH5_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 5 1 = q11EdgeS004G017082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8771484766283197497889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH6)) = q11EdgeS004G017082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F02AtanDown ^ 2) 5 0 q11EdgeS004G017082F02AtanH6 q11EdgeS004G017082F02AtanH5 q11EdgeS004G017082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b450416148a53126 : q11EdgeS004G017082F02AtanH4 = N3.frac (13219240652864372144286935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanH4_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 4 2 = q11EdgeS004G017082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH4 = N3.frac (13219240652864372144286935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b450416148a53126
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8771484766283197497889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8771484766283197497889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH5) = N3.frac (-8771484766283197497889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8771484766283197497889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219240652864372144286935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH5)) = N3.frac (13219240652864372144286935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219240652864372144286935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219240652864372144286935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH5)) = q11EdgeS004G017082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F02AtanDown ^ 2) 4 1 q11EdgeS004G017082F02AtanH5 q11EdgeS004G017082F02AtanH4 q11EdgeS004G017082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0edc02a7bc71f458 : q11EdgeS004G017082F02AtanH3 = N3.frac (143876995519700369169332239021829748408190812293119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanH3_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 3 3 = q11EdgeS004G017082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH3 = N3.frac (143876995519700369169332239021829748408190812293119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0edc02a7bc71f458
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F02AtanH4 = N3.frac (13219240652864372144286935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b450416148a53126
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8771484766283197497889 : Int) * (13219240652864372144286935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115952368008431390404651345297467219678072780215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH4) = N3.frac (-115952368008431390404651345297467219678072780215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115952368008431390404651345297467219678072780215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143876995519700369169332239021829748408190812293119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH4)) = N3.frac (143876995519700369169332239021829748408190812293119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143876995519700369169332239021829748408190812293119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143876995519700369169332239021829748408190812293119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH4)) = q11EdgeS004G017082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F02AtanDown ^ 2) 3 2 q11EdgeS004G017082F02AtanH4 q11EdgeS004G017082F02AtanH3 q11EdgeS004G017082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58b4ea2479174d87 : q11EdgeS004G017082F02AtanH2 = N3.frac (174016420217046014595754781275885793876169489552650559101324839811360982259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanH2_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 2 4 = q11EdgeS004G017082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH2 = N3.frac (174016420217046014595754781275885793876169489552650559101324839811360982259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58b4ea2479174d87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F02AtanH3 = N3.frac (143876995519700369169332239021829748408190812293119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0edc02a7bc71f458
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8771484766283197497889 : Int) * (143876995519700369169332239021829748408190812293119 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-180287839202806806598334259532627838150283247607143550542834823321675113 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH3) = N3.frac (-180287839202806806598334259532627838150283247607143550542834823321675113) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-180287839202806806598334259532627838150283247607143550542834823321675113 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174016420217046014595754781275885793876169489552650559101324839811360982259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH3)) = N3.frac (174016420217046014595754781275885793876169489552650559101324839811360982259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174016420217046014595754781275885793876169489552650559101324839811360982259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174016420217046014595754781275885793876169489552650559101324839811360982259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH3)) = q11EdgeS004G017082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F02AtanDown ^ 2) 2 3 q11EdgeS004G017082F02AtanH3 q11EdgeS004G017082F02AtanH2 q11EdgeS004G017082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a68d2dbdce0292d2 : q11EdgeS004G017082F02AtanH1 = N3.frac (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanH1_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 1 5 = q11EdgeS004G017082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH1 = N3.frac (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a68d2dbdce0292d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F02AtanH2 = N3.frac (174016420217046014595754781275885793876169489552650559101324839811360982259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58b4ea2479174d87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8771484766283197497889 : Int) * (174016420217046014595754781275885793876169489552650559101324839811360982259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1526382379016954545344744937873391411999376091882922132223646447088195280671195931325510118951251 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH2) = N3.frac (-1526382379016954545344744937873391411999376091882922132223646447088195280671195931325510118951251) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1526382379016954545344744937873391411999376091882922132223646447088195280671195931325510118951251 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH2)) = N3.frac (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH2)) = q11EdgeS004G017082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F02AtanDown ^ 2) 1 4 q11EdgeS004G017082F02AtanH2 q11EdgeS004G017082F02AtanH1 q11EdgeS004G017082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49f659bcddef83ab : q11EdgeS004G017082F02AtanH0 = N3.frac (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanH0_exact : hsum (-q11EdgeS004G017082F02AtanDown ^ 2) 0 6 = q11EdgeS004G017082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge8 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (-8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F02AtanH0 = N3.frac (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49f659bcddef83ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F02AtanH1 = N3.frac (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a68d2dbdce0292d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8771484766283197497889 : Int) * (350911478547933209049833836580102707497446870096964784909038218843578059473134494822463234225583789 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3078014688397109196671415016148907751159903612435818948135270274197803775638415725123191856154495625874438251635120121421 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH1) = N3.frac (-3078014688397109196671415016148907751159903612435818948135270274197803775638415725123191856154495625874438251635120121421) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3078014688397109196671415016148907751159903612435818948135270274197803775638415725123191856154495625874438251635120121421 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH1)) = N3.frac (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F02AtanDown ^ 2)) * q11EdgeS004G017082F02AtanH1)) = q11EdgeS004G017082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F02AtanDown ^ 2) 0 5 q11EdgeS004G017082F02AtanH1 q11EdgeS004G017082F02AtanH0 q11EdgeS004G017082F02AtanH1_exact hBridge33
theorem q11EdgeS004G017082F02AtanP0_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_caaca5d8c759c5b2 : q11EdgeS004G017082F02AtanP1 = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanP1_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP1 = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caaca5d8c759c5b2
  have hBridge2 : q11EdgeS004G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge10 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8771484766283197497889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02AtanP0 * (q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8771484766283197497889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8771484766283197497889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F02AtanP0 * (q11EdgeS004G017082F02AtanDown ^ 2)) = q11EdgeS004G017082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02AtanDown ^ 2) 0 q11EdgeS004G017082F02AtanP0 q11EdgeS004G017082F02AtanP1 q11EdgeS004G017082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15fae96cb5626316 : q11EdgeS004G017082F02AtanP2 = N3.frac (76938945005138199833085562140758590159456321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanP2_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP2 = N3.frac (76938945005138199833085562140758590159456321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15fae96cb5626316
  have hBridge2 : q11EdgeS004G017082F02AtanP1 = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caaca5d8c759c5b2
  have hBridge3 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge10 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8771484766283197497889 : Int) * (8771484766283197497889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76938945005138199833085562140758590159456321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02AtanP1 * (q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (76938945005138199833085562140758590159456321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76938945005138199833085562140758590159456321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76938945005138199833085562140758590159456321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F02AtanP1 * (q11EdgeS004G017082F02AtanDown ^ 2)) = q11EdgeS004G017082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02AtanDown ^ 2) 1 q11EdgeS004G017082F02AtanP1 q11EdgeS004G017082F02AtanP2 q11EdgeS004G017082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7901b602901684ac : q11EdgeS004G017082F02AtanP3 = N3.frac (674868784046470428276248263533593829904022489651447133639785206369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanP3_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP3 = N3.frac (674868784046470428276248263533593829904022489651447133639785206369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7901b602901684ac
  have hBridge2 : q11EdgeS004G017082F02AtanP2 = N3.frac (76938945005138199833085562140758590159456321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15fae96cb5626316
  have hBridge3 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge10 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76938945005138199833085562140758590159456321 : Int) * (8771484766283197497889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (674868784046470428276248263533593829904022489651447133639785206369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02AtanP2 * (q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (674868784046470428276248263533593829904022489651447133639785206369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674868784046470428276248263533593829904022489651447133639785206369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (674868784046470428276248263533593829904022489651447133639785206369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F02AtanP2 * (q11EdgeS004G017082F02AtanDown ^ 2)) = q11EdgeS004G017082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02AtanDown ^ 2) 2 q11EdgeS004G017082F02AtanP2 q11EdgeS004G017082F02AtanP3 q11EdgeS004G017082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b32d755e49ef7533 : q11EdgeS004G017082F02AtanP4 = N3.frac (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanP4_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP4 = N3.frac (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b32d755e49ef7533
  have hBridge2 : q11EdgeS004G017082F02AtanP3 = N3.frac (674868784046470428276248263533593829904022489651447133639785206369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7901b602901684ac
  have hBridge3 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge10 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674868784046470428276248263533593829904022489651447133639785206369 : Int) * (8771484766283197497889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02AtanP3 * (q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F02AtanP3 * (q11EdgeS004G017082F02AtanDown ^ 2)) = q11EdgeS004G017082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02AtanDown ^ 2) 3 q11EdgeS004G017082F02AtanP3 q11EdgeS004G017082F02AtanP4 q11EdgeS004G017082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f386435d62a4a481 : q11EdgeS004G017082F02AtanP5 = N3.frac (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanP5_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP5 = N3.frac (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f386435d62a4a481
  have hBridge2 : q11EdgeS004G017082F02AtanP4 = N3.frac (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b32d755e49ef7533
  have hBridge3 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge10 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5919601258503680348739959589208535351755623364423889016661416293152597846521098306855041 : Int) * (8771484766283197497889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02AtanP4 * (q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F02AtanP4 * (q11EdgeS004G017082F02AtanDown ^ 2)) = q11EdgeS004G017082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02AtanDown ^ 2) 4 q11EdgeS004G017082F02AtanP4 q11EdgeS004G017082F02AtanP5 q11EdgeS004G017082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7302d0ce71718df1 : q11EdgeS004G017082F02AtanP6 = N3.frac (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanP6_exact : (q11EdgeS004G017082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G017082F02AtanP6 = N3.frac (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7302d0ce71718df1
  have hBridge2 : q11EdgeS004G017082F02AtanP5 = N3.frac (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f386435d62a4a481
  have hBridge3 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93656205167 : Int) * (-93656205167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8771484766283197497889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F02AtanDown ^ 2) = (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanDown) := pow_two q11EdgeS004G017082F02AtanDown
  have hBridge10 : (q11EdgeS004G017082F02AtanDown ^ 2) = N3.frac (8771484766283197497889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51923692261435876398814940591059301324671731193337403896310646582869343850592052929962410185554947947826508449 : Int) * (8771484766283197497889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F02AtanP5 * (q11EdgeS004G017082F02AtanDown ^ 2)) = N3.frac (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F02AtanP5 * (q11EdgeS004G017082F02AtanDown ^ 2)) = q11EdgeS004G017082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F02AtanDown ^ 2) 5 q11EdgeS004G017082F02AtanP5 q11EdgeS004G017082F02AtanP6 q11EdgeS004G017082F02AtanP5_exact hBridge19
def q11EdgeS004G017082F02AtanSeries : QI := ⟨((-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169 : Rat) / (6435 * 2 ^ 520)), ((-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G017082F02AtanShifted : QI := ⟨((337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807 : Rat) / (613689422607421875 * 2 ^ 520)), ((337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G017082F02AtanPositive : QI := ⟨((2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G017082F02AtanValue : QI := ⟨((48474456655 : Rat) / 34359738368), ((775591306481 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8bc0d9daf4e5a6d7 : q11EdgeS004G017082F02AtanSeries.lo = N3.frac (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_193aa7ae1f00b80f : q11EdgeS004G017082F02AtanSeries.hi = N3.frac (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanSeries_exact : atser q11EdgeS004G017082F02AtanRatio = q11EdgeS004G017082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082F02AtanRatio q11EdgeS004G017082F02AtanDown q11EdgeS004G017082F02AtanUp q11EdgeS004G017082F02AtanH0 q11EdgeS004G017082F02AtanP6 q11EdgeS004G017082F02AtanSeries
    q11EdgeS004G017082F02AtanDown_exact q11EdgeS004G017082F02AtanUp_exact q11EdgeS004G017082F02AtanH0_exact q11EdgeS004G017082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F02AtanDown = N3.frac (-93656205167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082F02AtanUp = N3.frac (-46828102583) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082F02AtanH0 = N3.frac (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49f659bcddef83ab
  have hBridge7 : q11EdgeS004G017082F02AtanP6 = N3.frac (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7302d0ce71718df1
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-93656205167 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93656205166 rfl
  have hBridge11 : q11EdgeS004G017082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-93656205167 : Int) * (1275135674964622642683008575125341970042044463838029819903041111213422769122697975616551258017513730934897631874874889099699 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-119424368390247723689853582456759360287293683921351033069903278359039987189264674200919287941860219663678407331015721485977781461944733 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanH0) = N3.frac (-119424368390247723689853582456759360287293683921351033069903278359039987189264674200919287941860219663678407331015721485977781461944733) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082F02AtanDown) = N3.frac (93656205167) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93656205167) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93656205167 : Int) * (455447875680361538847661264090233956432099887012373576472721024996038580864424338424521803936271665103656231141121890442623918164161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) = N3.frac (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) / (13 : Rat)) = N3.frac (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-119424368390247723689853582456759360287293683921351033069903278359039987189264674200919287941860219663678407331015721485977781461944733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanH0) - (((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) / (13 : Rat))) = N3.frac (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-119424368390247723689853582456759360287293683921351033069903278359039987189264674200919287941860219663678407331015721485977781461944733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (42655519687594249995052404107753521024634886322668378345778724495783524691686046050835255613320407259996742305590886301849282121404080602419887 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1876877631695794230973655695857281100615674576749715215363226667121944146665732465963329139614469245513558724077527406352910862510442931376309999208542537179039 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanH0) + (((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) / (13 : Rat))) = N3.frac (-1876877631695794230973655695857281100615674576749715215363226667121944146665732465963329139614469245513558724077527406352910862510442931376309999208542537179039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46828102583 : Int) * 1099511627776 - (-93656205167 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G017082F02AtanUp - q11EdgeS004G017082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1876877631695794230973655695857281100615674576749715215363226667121944146665732465963329139614469245513558724077527406352910862510442931376309999208542537179039 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanH0) + (((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F02AtanUp - q11EdgeS004G017082F02AtanDown)) = N3.frac (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082F02AtanSeries.lo = N3.frac (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bc0d9daf4e5a6d7
  have hBridge53 : q11EdgeS004G017082F02AtanSeries.hi = N3.frac (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_193aa7ae1f00b80f
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanH0) - (((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) / (13 : Rat))) = q11EdgeS004G017082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082F02AtanDown * q11EdgeS004G017082F02AtanH0) + (((-q11EdgeS004G017082F02AtanDown) * q11EdgeS004G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F02AtanUp - q11EdgeS004G017082F02AtanDown)) = q11EdgeS004G017082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_181ca9464b2a3c86 : q11EdgeS004G017082F02AtanShifted.lo = N3.frac (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93fafe26f634cc23 : q11EdgeS004G017082F02AtanShifted.hi = N3.frac (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanShifted_exact : atanS q11EdgeS004G017082F02AtanReduced = q11EdgeS004G017082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082F02AtanReduced q11EdgeS004G017082F02AtanRatio q11EdgeS004G017082F02AtanIndex q11EdgeS004G017082F02AtanSeries q11EdgeS004G017082F02AtanShifted
    q11EdgeS004G017082F02AtanIndex_exact q11EdgeS004G017082F02AtanRatio_exact q11EdgeS004G017082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082F02AtanSeries.lo = N3.frac (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bc0d9daf4e5a6d7
  have hBridge9 : q11EdgeS004G017082F02AtanSeries.hi = N3.frac (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_193aa7ae1f00b80f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1876877631695836459938146414164776202495741252735529603900686108816506467602983291652773908800059572416615911280714803127793397487881762165610189248338932867169 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G017082F02AtanSeries.lo) = N3.frac (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1876877631675705779052372285848340522441955551572222986315177577766165471630543198824023947848995075740345153243113920051144610892110723652813779092596559896479 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G017082F02AtanSeries.hi) = N3.frac (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082F02AtanShifted.lo = N3.frac (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_181ca9464b2a3c86
  have hBridge21 : q11EdgeS004G017082F02AtanShifted.hi = N3.frac (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93fafe26f634cc23
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G017082F02AtanSeries.lo) = q11EdgeS004G017082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G017082F02AtanSeries.hi) = q11EdgeS004G017082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c942fc760a32c08 : q11EdgeS004G017082F02AtanPositive.lo = N3.frac (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9752efbeafa63e74 : q11EdgeS004G017082F02AtanPositive.hi = N3.frac (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F02AtanPositive_exact : atanP q11EdgeS004G017082F02AtanMagnitude = q11EdgeS004G017082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082F02AtanMagnitude q11EdgeS004G017082F02AtanReduced q11EdgeS004G017082F02AtanShifted q11EdgeS004G017082F02AtanPositive
    q11EdgeS004G017082F02AtanReduced_exact q11EdgeS004G017082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F02AtanMagnitude = N3.frac (1632813840673043565061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (1632813840673043565061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369304591210543565060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082F02AtanShifted.lo = N3.frac (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_181ca9464b2a3c86
  have hBridge24 : q11EdgeS004G017082F02AtanShifted.hi = N3.frac (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93fafe26f634cc23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (337036635965134692691560529580221320084105284728112214064038876552450771855275324729770752185182385912802189353943914645197779328269796943946797498931466571329173208080205969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F02AtanShifted.hi) = N3.frac (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (337036635963214881354094375361607108661214217909360365562963384913622192307212669739707186803538288263067746707415924004755151577913578812474659079921251806388538111334397807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F02AtanShifted.lo) = N3.frac (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082F02AtanPositive.lo = N3.frac (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c942fc760a32c08
  have hBridge46 : q11EdgeS004G017082F02AtanPositive.hi = N3.frac (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9752efbeafa63e74
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F02AtanShifted.hi) = q11EdgeS004G017082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F02AtanShifted.lo) = q11EdgeS004G017082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082F02AtanValue_exact : atanI q11EdgeS004G017082F02AtanArgument = q11EdgeS004G017082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082F02AtanArgument q11EdgeS004G017082F02AtanMagnitude q11EdgeS004G017082F02AtanPositive q11EdgeS004G017082F02AtanValue
    q11EdgeS004G017082F02AtanMagnitude_exact q11EdgeS004G017082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F02AtanArgument = N3.frac (1632813840673043565061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (1632813840673043565061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1632813840673043565061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F02AtanPositive.lo = N3.frac (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c942fc760a32c08
  have hBridge10 : q11EdgeS004G017082F02AtanPositive.hi = N3.frac (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9752efbeafa63e74
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1551182612960 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201023721291836047301040502871899375022374832778897749165843297829169674186232613642548190849635342076499564161525692028052072195821593355539357239858851210422456737842855936 rfl
  have hInt13 : (2971730932386364868733149274400549888048670831547877294205644312972208821599682054214315811771944378585294500074320813127692108594549073828496598498013525449168672467940652911 : Int) * 1099511627776 < ((1551182612960 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1905403134889331246052447067036660679429034323849814442866654697540692423800175462424836113562083983050096017074559213666379232391455657074277550263904604789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G017082F02AtanPositive.lo) = N3.frac (1551182612960) 1099511627776 := root129_rdn_cert (1551182612960 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1551182612962 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205451765371103741316901382867235425169709886907245438110368100780924635463774348705278142601339671397423433048903585237297913233938508030073156106830224516188161206206332927 rfl
  have hInt17 : (2971730932388284680081147562900069935938329336216171942978976850394180962107907199181228687643520516615365864242907400393767714251085716488440893439960126466258392102205278353 : Int) * 1099511627776 ≤ (1551182612962 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1900975090810063552036586187041324629281699269721466753922129894588937462522633727362106161810379653729172148187181320457133391353338742399743751396933231483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G017082F02AtanPositive.hi) = N3.frac (1551182612962) 1099511627776 := root129_rup_cert (1551182612962 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082F02AtanValue.lo = N3.frac (48474456655) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G017082F02AtanValue.hi = N3.frac (775591306481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551182612960 : Int) * 34359738368 = (48474456655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082F02AtanPositive.lo) = q11EdgeS004G017082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551182612962 : Int) * 549755813888 = (775591306481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082F02AtanPositive.hi) = q11EdgeS004G017082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082F02 : EV := ⟨⟨((3879450351493 : Rat) / 1099511627776), ((3879450356333 : Rat) / 1099511627776)⟩, ⟨((423081303275 : Rat) / 274877906944), ((3384650428303 : Rat) / 2199023255552)⟩, ⟨((48474456655 : Rat) / 34359738368), ((775591306481 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G017082F02AtU_exact : edge q11EdgeS004G017082F02U q11EdgeS004G017082Y = q11EdgeS004G017082F02 := by
  refine q11Edge082_exact q11EdgeS004G017082F02U q11EdgeS004G017082Y q11EdgeS004G017082F02LogArgument q11EdgeS004G017082F02AtanArgument q11EdgeS004G017082F02LogValue q11EdgeS004G017082F02AtanValue q11EdgeS004G017082F02
    q11EdgeS004G017082F02LogArgument_exact q11EdgeS004G017082F02AtanArgument_exact q11EdgeS004G017082F02LogValue_exact q11EdgeS004G017082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F02U = N3.frac (1632813840673043565061) (354871197835153445000) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (354871197835153445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354871197835153444999 rfl
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (1632813840673043565061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1632813840673043565061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082F02LogValue.lo = N3.frac (423081303275) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G017082F02LogValue.hi = N3.frac (3384650428303) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (423081303275 : Int) * (274877906944 : Int) = (423081303275 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) = N3.frac (423081303275) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3384650428303 : Int) * (2199023255552 : Int) = (3384650428303 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) = N3.frac (3384650428303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082F02AtanValue.lo = N3.frac (48474456655) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G017082F02AtanValue.hi = N3.frac (775591306481) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((423081303275 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (148203396331 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) - (1 : Rat)) = N3.frac (148203396331) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (97546252095637122906671022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1632813840673043565061 : Int) * (148203396331 : Int) * (97546252095637122906671022080000 : Int) = (241988556764009363260764567191191 : Int) * 354871197835153445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) - (1 : Rat))) = N3.frac (241988556764009363260764567191191) (97546252095637122906671022080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (76208009449716502270836736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (48474456655 : Int) * (76208009449716502270836736 : Int) = (79834173070384614362109375 : Int) * 70974239567030689 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.lo) = N3.frac (79834173070384614362109375) (76208009449716502270836736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (97546252095637122906671022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (76208009449716502270836736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (97546252095637122906671022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((241988556764009363260764567191191 : Int) * 76208009449716502270836736 + (79834173070384614362109375 : Int) * 97546252095637122906671022080000) * (97546252095637122906671022080000 : Int) = (344176298294101669644264567191191 : Int) * 97546252095637122906671022080000 * 76208009449716502270836736 := rfl
  have hBridge57 : ((q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.lo)) = N3.frac (344176298294101669644264567191191) (97546252095637122906671022080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3384650428303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1185627172751 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) - (1 : Rat)) = N3.frac (1185627172751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1632813840673043565061 : Int) * (1185627172751 : Int) * (780370016765096983253368176640000 : Int) = (1935908457545882413021527154852811 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) - (1 : Rat))) = N3.frac (1935908457545882413021527154852811) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (775591306481 : Int) * (1219328151195464036333387776 : Int) = (1277346769127800762602890625 : Int) * 70974239567030689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.hi) = N3.frac (1277346769127800762602890625) (1219328151195464036333387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1935908457545882413021527154852811 : Int) * 1219328151195464036333387776 + (1277346769127800762602890625 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (2753410389787674901087377154852811 : Int) * 780370016765096983253368176640000 * 1219328151195464036333387776 := rfl
  have hBridge77 : ((q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.hi)) = N3.frac (2753410389787674901087377154852811) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (97546252095637122906671022080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3879450351493 : Int) * 97546252095637122906671022080000 ≤ (344176298294101669644264567191191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21634458140602692012976652681216 rfl
  have hInt80 : (344176298294101669644264567191191 : Int) * 1099511627776 < ((3879450351493 : Int)+1) * 97546252095637122906671022080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75911793955034430893694369398783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.lo))) = N3.frac (3879450351493) 1099511627776 := root129_rdn_cert (3879450351493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3879450356333 : Int)-1) * 780370016765096983253368176640000 < (2753410389787674901087377154852811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632771894064438433412721814798335 rfl
  have hInt84 : (2753410389787674901087377154852811 : Int) * 1099511627776 ≤ (3879450356333 : Int) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147598122700658549840646361841664 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.hi))) = N3.frac (3879450356333) 1099511627776 := root129_rup_cert (3879450356333 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082F02.g.lo = N3.frac (3879450351493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3879450351493 : Int) * 1099511627776 = (3879450351493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.lo))) = q11EdgeS004G017082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082F02.g.hi = N3.frac (3879450356333) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3879450356333 : Int) * 1099511627776 = (3879450356333 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F02AtanValue.hi))) = q11EdgeS004G017082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082F02.l.lo = N3.frac (423081303275) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (423081303275 : Int) * 274877906944 = (423081303275 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.lo) = q11EdgeS004G017082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082F02.l.hi = N3.frac (3384650428303) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3384650428303 : Int) * 2199023255552 = (3384650428303 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F02LogValue.hi) = q11EdgeS004G017082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082F02.a.lo = N3.frac (48474456655) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (48474456655 : Int) * 34359738368 = (48474456655 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G017082F02AtanValue.lo = q11EdgeS004G017082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082F02.a.hi = N3.frac (775591306481) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (775591306481 : Int) * 549755813888 = (775591306481 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G017082F02AtanValue.hi = q11EdgeS004G017082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082F02_exact : edge (q11EdgeS004G017082X + frequencyEdge 2) q11EdgeS004G017082Y = q11EdgeS004G017082F02 := by
  rw [q11EdgeS004G017082F02U_exact]
  exact q11EdgeS004G017082F02AtU_exact

end Li2Lean.P0.Q11Data
end
