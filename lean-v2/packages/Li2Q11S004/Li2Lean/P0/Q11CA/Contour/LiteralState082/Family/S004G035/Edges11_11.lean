/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082F02U : Rat := ((4474474162299142829 : Rat) / 1054187765894605000)
def q11EdgeS004G035082F02LogArgument : Rat := ((21139132261995036337696280028142123241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082F02AtanArgument : Rat := ((4474474162299142829 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082F02U_exact : q11EdgeS004G035082X + frequencyEdge 2 = q11EdgeS004G035082F02U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 2 + (5 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (4474474162299142829 : Int) * 1054187765894605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G035082X + frequencyEdge 2) = N3.frac (4474474162299142829) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082F02U = N3.frac (4474474162299142829) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4474474162299142829 : Int) * 1054187765894605000 = (4474474162299142829 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X + frequencyEdge 2) = q11EdgeS004G035082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082F02LogArgument_exact : q11EdgeS004G035082F02U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082F02LogArgument := by
  have hBridge1 : q11EdgeS004G035082F02U = N3.frac (4474474162299142829) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4474474162299142829 : Int) * (4474474162299142829 : Int) * (1111311845761858516815968106025000000 : Int) = (20020919029082615962305655028142123241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082F02U * q11EdgeS004G035082F02U) = N3.frac (20020919029082615962305655028142123241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02U ^ 2) = (q11EdgeS004G035082F02U * q11EdgeS004G035082F02U) := pow_two q11EdgeS004G035082F02U
  have hBridge8 : (q11EdgeS004G035082F02U ^ 2) = N3.frac (20020919029082615962305655028142123241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((20020919029082615962305655028142123241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (21139132261995036337696280028142123241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082F02U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (21139132261995036337696280028142123241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082F02LogArgument = N3.frac (21139132261995036337696280028142123241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21139132261995036337696280028142123241 : Int) * 1111311845761858516815968106025000000 = (21139132261995036337696280028142123241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082F02U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082F02AtanArgument_exact : q11EdgeS004G035082F02U / q11EdgeS004G035082Y = q11EdgeS004G035082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G035082F02U = N3.frac (4474474162299142829) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4474474162299142829 : Int) * 210837553178921 * (1057456019375000000 : Int) = (4474474162299142829 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082F02U / q11EdgeS004G035082Y) = N3.frac (4474474162299142829) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082F02AtanArgument = N3.frac (4474474162299142829) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4474474162299142829 : Int) * 1057456019375000000 = (4474474162299142829 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082F02U / q11EdgeS004G035082Y) = q11EdgeS004G035082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082F02LogK : Int := 4
def q11EdgeS004G035082F02LogDown : Rat := ((1307166942597 : Rat) / 1099511627776)
def q11EdgeS004G035082F02LogUp : Rat := ((653583471299 : Rat) / 549755813888)
def q11EdgeS004G035082F02LogY : Rat := ((207655314821 : Rat) / 2406678570373)
theorem q11EdgeS004G035082F02LogK_exact : logRed q11EdgeS004G035082F02LogArgument = q11EdgeS004G035082F02LogK := by
  have hBridge1 : q11EdgeS004G035082F02LogArgument = N3.frac (21139132261995036337696280028142123241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (405395556493441255931748659332110361 : Int) * 21139132261995036337696280028142123241 + (-7711346117493223229613649716635117515 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082F02LogArgument.num = (21139132261995036337696280028142123241 : Int) ∧ q11EdgeS004G035082F02LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (405395556493441255931748659332110361) (-7711346117493223229613649716635117515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 21139132261995036337696280028142123241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21139132261995036337696280028142123241 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21139132261995036337696280028142123241 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17780989532189736269055489696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21139132261995036337696280028142123241 : Int) * 1 * (17780989532189736269055489696400000000 : Int) = (21139132261995036337696280028142123241 : Int) * 1111311845761858516815968106025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082F02LogArgument / pow2z (4 : Int)) = N3.frac (21139132261995036337696280028142123241) (17780989532189736269055489696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17780989532189736269055489696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17780989532189736269055489696399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (21139132261995036337696280028142123241 : Int) * 3 ≤ (4 : Int) * 17780989532189736269055489696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7706561342773836063133118701173630277 rfl
  have hBridge42 : (q11EdgeS004G035082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (17780989532189736269055489696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17780989532189736269055489696399999999 rfl
  have hInt45 : (2 : Int) * 17780989532189736269055489696400000000 ≤ (21139132261995036337696280028142123241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27855417721605636474977860691626369723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 119 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G035082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21139132261995036337696280028142123241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G035082F02LogDown_exact : rdn (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK) = q11EdgeS004G035082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogArgument = N3.frac (21139132261995036337696280028142123241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17780989532189736269055489696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21139132261995036337696280028142123241 : Int) * 1 * (17780989532189736269055489696400000000 : Int) = (21139132261995036337696280028142123241 : Int) * 1111311845761858516815968106025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK) = N3.frac (21139132261995036337696280028142123241) (17780989532189736269055489696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17780989532189736269055489696400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1307166942597 : Int) * 17780989532189736269055489696400000000 ≤ (21139132261995036337696280028142123241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16600431567680236260641256233910742016 rfl
  have hInt18 : (21139132261995036337696280028142123241 : Int) * 1099511627776 < ((1307166942597 : Int)+1) * 17780989532189736269055489696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180557964509500008414233462489257983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK)) = N3.frac (1307166942597) 1099511627776 := root129_rdn_cert (1307166942597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F02LogDown = N3.frac (1307166942597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307166942597 : Int) * 1099511627776 = (1307166942597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK)) = q11EdgeS004G035082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F02LogUp_exact : rup (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK) = q11EdgeS004G035082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogArgument = N3.frac (21139132261995036337696280028142123241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17780989532189736269055489696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21139132261995036337696280028142123241 : Int) * 1 * (17780989532189736269055489696400000000 : Int) = (21139132261995036337696280028142123241 : Int) * 1111311845761858516815968106025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK) = N3.frac (21139132261995036337696280028142123241) (17780989532189736269055489696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17780989532189736269055489696400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1307166942598 : Int)-1) * 17780989532189736269055489696400000000 < (21139132261995036337696280028142123241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16600431567680236260641256233910742015 rfl
  have hInt18 : (21139132261995036337696280028142123241 : Int) * 1099511627776 ≤ (1307166942598 : Int) * 17780989532189736269055489696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1180557964509500008414233462489257984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK)) = N3.frac (1307166942598) 1099511627776 := root129_rup_cert (1307166942598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F02LogUp = N3.frac (653583471299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307166942598 : Int) * 549755813888 = (653583471299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082F02LogArgument / pow2z q11EdgeS004G035082F02LogK)) = q11EdgeS004G035082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F02LogY_exact : logCoordinate q11EdgeS004G035082F02LogDown = q11EdgeS004G035082F02LogY := by
  have hBridge1 : q11EdgeS004G035082F02LogDown = N3.frac (1307166942597) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1307166942597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (207655314821 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082F02LogDown - (1 : Rat)) = N3.frac (207655314821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1307166942597 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2406678570373 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082F02LogDown + (1 : Rat)) = N3.frac (2406678570373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207655314821 : Int) * 1099511627776 * (2406678570373 : Int) = (207655314821 : Int) * 1099511627776 * (2406678570373 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082F02LogDown - (1 : Rat)) / (q11EdgeS004G035082F02LogDown + (1 : Rat))) = N3.frac (207655314821) (2406678570373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082F02LogDown = ((q11EdgeS004G035082F02LogDown - (1 : Rat)) / (q11EdgeS004G035082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082F02LogDown = N3.frac (207655314821) (2406678570373) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt23 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207655314821 : Int) * 2406678570373 = (207655314821 : Int) * 2406678570373 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082F02LogDown = q11EdgeS004G035082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082F02LogH0 : Rat := ((3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636 : Rat) / 3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255)
def q11EdgeS004G035082F02LogH1 : Rat := ((186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741 : Rat) / 557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095)
def q11EdgeS004G035082F02LogH2 : Rat := ((19340176865150082860075007626160262357214751169142708435849947575321675403936 : Rat) / 96186416373504469281711849521506117959834692720940087940293496275114399326055)
def q11EdgeS004G035082F02LogH3 : Rat := ((477234921532523199891298964067693745094711154719945 : Rat) / 3321295815337655998600990055381225870471754636225459)
def q11EdgeS004G035082F02LogH4 : Rat := ((64101205719979575847308788 : Rat) / 573418072368170084222553771)
def q11EdgeS004G035082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F02LogP1 : Rat := ((43120729773408622262041 : Rat) / 5792101741092627113359129)
def q11EdgeS004G035082F02LogP2 : Rat := ((1859397336191328811810570885046421503669485681 : Rat) / 33548442579168242410111010660416422934058127638641)
def q11EdgeS004G035082F02LogP3 : Rat := ((80178570075302113865420308533599840492231464092415650233997279334921 : Rat) / 194315992673746402589316867720214379716837763072606238263219184394170503689)
def q11EdgeS004G035082F02LogP4 : Rat := ((3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761 : Rat) / 1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881)
def q11EdgeS004G035082F02LogP5 : Rat := ((149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201 : Rat) / 6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649)
def q11EdgeS004G035082F02LogP6 : Rat := ((6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241 : Rat) / 37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721)
theorem q11EdgeS004G035082F02LogH6_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 6 0 = q11EdgeS004G035082F02LogH6 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082F02LogH5_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 5 1 = q11EdgeS004G035082F02LogH5 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43120729773408622262041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5792101741092627113359129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH6)) = q11EdgeS004G035082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 5 0 q11EdgeS004G035082F02LogH6 q11EdgeS004G035082F02LogH5 q11EdgeS004G035082F02LogH6_exact hBridge32
theorem q11EdgeS004G035082F02LogH4_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 4 2 = q11EdgeS004G035082F02LogH4 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH4 = N3.frac (64101205719979575847308788) (573418072368170084222553771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63713119152018898246950419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43120729773408622262041 : Int) * (1 : Int) * (63713119152018898246950419 : Int) = (43120729773408622262041 : Int) * 5792101741092627113359129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH5) = N3.frac (43120729773408622262041) (63713119152018898246950419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63713119152018898246950419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (573418072368170084222553771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63713119152018898246950419 + (43120729773408622262041 : Int) * 9) * (573418072368170084222553771 : Int) = (64101205719979575847308788 : Int) * 9 * 63713119152018898246950419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH5)) = N3.frac (64101205719979575847308788) (573418072368170084222553771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573418072368170084222553771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573418072368170084222553771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64101205719979575847308788 : Int) * 573418072368170084222553771 = (64101205719979575847308788 : Int) * 573418072368170084222553771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH5)) = q11EdgeS004G035082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 4 1 q11EdgeS004G035082F02LogH5 q11EdgeS004G035082F02LogH4 q11EdgeS004G035082F02LogH5_exact hBridge32
theorem q11EdgeS004G035082F02LogH3_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 3 3 = q11EdgeS004G035082F02LogH3 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH3 = N3.frac (477234921532523199891298964067693745094711154719945) (3321295815337655998600990055381225870471754636225459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F02LogH4 = N3.frac (64101205719979575847308788) (573418072368170084222553771) := rfl
  have hInt19 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (573418072368170084222553771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3321295815337655998600990055381225870471754636225459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43120729773408622262041 : Int) * (64101205719979575847308788 : Int) * (3321295815337655998600990055381225870471754636225459 : Int) = (2764090770000914376871813298947192170174778116308 : Int) * 5792101741092627113359129 * 573418072368170084222553771 := rfl
  have hBridge23 : ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH4) = N3.frac (2764090770000914376871813298947192170174778116308) (3321295815337655998600990055381225870471754636225459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3321295815337655998600990055381225870471754636225459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3321295815337655998600990055381225870471754636225459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3321295815337655998600990055381225870471754636225459 + (2764090770000914376871813298947192170174778116308 : Int) * 7) * (3321295815337655998600990055381225870471754636225459 : Int) = (477234921532523199891298964067693745094711154719945 : Int) * 7 * 3321295815337655998600990055381225870471754636225459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH4)) = N3.frac (477234921532523199891298964067693745094711154719945) (3321295815337655998600990055381225870471754636225459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3321295815337655998600990055381225870471754636225459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3321295815337655998600990055381225870471754636225459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (477234921532523199891298964067693745094711154719945 : Int) * 3321295815337655998600990055381225870471754636225459 = (477234921532523199891298964067693745094711154719945 : Int) * 3321295815337655998600990055381225870471754636225459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH4)) = q11EdgeS004G035082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 3 2 q11EdgeS004G035082F02LogH4 q11EdgeS004G035082F02LogH3 q11EdgeS004G035082F02LogH4_exact hBridge32
theorem q11EdgeS004G035082F02LogH2_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 2 4 = q11EdgeS004G035082F02LogH2 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH2 = N3.frac (19340176865150082860075007626160262357214751169142708435849947575321675403936) (96186416373504469281711849521506117959834692720940087940293496275114399326055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F02LogH3 = N3.frac (477234921532523199891298964067693745094711154719945) (3321295815337655998600990055381225870471754636225459) := rfl
  have hInt19 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3321295815337655998600990055381225870471754636225459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19237283274700893856342369904301223591966938544188017588058699255022879865211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43120729773408622262041 : Int) * (477234921532523199891298964067693745094711154719945 : Int) * (19237283274700893856342369904301223591966938544188017588058699255022879865211 : Int) = (20578718089837800746527544371807753049562524990938169558249664059759107745 : Int) * 5792101741092627113359129 * 3321295815337655998600990055381225870471754636225459 := rfl
  have hBridge23 : ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH3) = N3.frac (20578718089837800746527544371807753049562524990938169558249664059759107745) (19237283274700893856342369904301223591966938544188017588058699255022879865211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19237283274700893856342369904301223591966938544188017588058699255022879865211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96186416373504469281711849521506117959834692720940087940293496275114399326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19237283274700893856342369904301223591966938544188017588058699255022879865211 + (20578718089837800746527544371807753049562524990938169558249664059759107745 : Int) * 5) * (96186416373504469281711849521506117959834692720940087940293496275114399326055 : Int) = (19340176865150082860075007626160262357214751169142708435849947575321675403936 : Int) * 5 * 19237283274700893856342369904301223591966938544188017588058699255022879865211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH3)) = N3.frac (19340176865150082860075007626160262357214751169142708435849947575321675403936) (96186416373504469281711849521506117959834692720940087940293496275114399326055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96186416373504469281711849521506117959834692720940087940293496275114399326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96186416373504469281711849521506117959834692720940087940293496275114399326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19340176865150082860075007626160262357214751169142708435849947575321675403936 : Int) * 96186416373504469281711849521506117959834692720940087940293496275114399326055 = (19340176865150082860075007626160262357214751169142708435849947575321675403936 : Int) * 96186416373504469281711849521506117959834692720940087940293496275114399326055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH3)) = q11EdgeS004G035082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 2 3 q11EdgeS004G035082F02LogH3 q11EdgeS004G035082F02LogH2 q11EdgeS004G035082F02LogH3_exact hBridge32
theorem q11EdgeS004G035082F02LogH1_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 1 5 = q11EdgeS004G035082F02LogH1 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH1 = N3.frac (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741) (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F02LogH2 = N3.frac (19340176865150082860075007626160262357214751169142708435849947575321675403936) (96186416373504469281711849521506117959834692720940087940293496275114399326055) := rfl
  have hInt19 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96186416373504469281711849521506117959834692720940087940293496275114399326055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43120729773408622262041 : Int) * (19340176865150082860075007626160262357214751169142708435849947575321675403936 : Int) * (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) = (833962540372065810916764017437813311199373214185629660934761137891460867159424082818302280714793376 : Int) * 5792101741092627113359129 * 96186416373504469281711849521506117959834692720940087940293496275114399326055 := rfl
  have hBridge23 : ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH2) = N3.frac (833962540372065810916764017437813311199373214185629660934761137891460867159424082818302280714793376) (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 + (833962540372065810916764017437813311199373214185629660934761137891460867159424082818302280714793376 : Int) * 3) * (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) = (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741 : Int) * 3 * 557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH2)) = N3.frac (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741) (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741 : Int) * 557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 = (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741 : Int) * 557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH2)) = q11EdgeS004G035082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 1 4 q11EdgeS004G035082F02LogH2 q11EdgeS004G035082F02LogH1 q11EdgeS004G035082F02LogH2_exact hBridge32
theorem q11EdgeS004G035082F02LogH0_exact : hsum (q11EdgeS004G035082F02LogY ^ 2) 0 6 = q11EdgeS004G035082F02LogH0 := by
  have hBridge1 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt2 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge6 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge8 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F02LogH0 = N3.frac (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636) (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F02LogH1 = N3.frac (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741) (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095) := rfl
  have hInt19 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43120729773408622262041 : Int) * (186541132455850603441223831778040493859549149782993302559750538531265168562213475996099028762308728741 : Int) * (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) = (8043789764254358583355796213651401992099625269035741534880577205861828025993815740146293051606728780464517219052746490020381 : Int) * 5792101741092627113359129 * 557121509746435612890921203281808041645049329706423018696447332180121123085162155739842179444781806095 := rfl
  have hBridge23 : ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH1) = N3.frac (8043789764254358583355796213651401992099625269035741534880577205861828025993815740146293051606728780464517219052746490020381) (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 + (8043789764254358583355796213651401992099625269035741534880577205861828025993815740146293051606728780464517219052746490020381 : Int) * 1) * (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) = (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636 : Int) * 1 * 3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH1)) = N3.frac (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636) (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636 : Int) * 3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 = (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636 : Int) * 3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F02LogY ^ 2) * q11EdgeS004G035082F02LogH1)) = q11EdgeS004G035082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 0 5 q11EdgeS004G035082F02LogH1 q11EdgeS004G035082F02LogH0 q11EdgeS004G035082F02LogH1_exact hBridge32
theorem q11EdgeS004G035082F02LogP0_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F02LogP0 := by
  have hBridge1 : q11EdgeS004G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082F02LogP1_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F02LogP1 := by
  have hBridge1 : q11EdgeS004G035082F02LogP1 = N3.frac (43120729773408622262041) (5792101741092627113359129) := rfl
  have hBridge2 : q11EdgeS004G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt4 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge8 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge10 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43120729773408622262041 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 1 * 5792101741092627113359129 := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogP0 * (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43120729773408622262041 : Int) * 5792101741092627113359129 = (43120729773408622262041 : Int) * 5792101741092627113359129 := rfl
  have hBridge19 : (q11EdgeS004G035082F02LogP0 * (q11EdgeS004G035082F02LogY ^ 2)) = q11EdgeS004G035082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 0 q11EdgeS004G035082F02LogP0 q11EdgeS004G035082F02LogP1 q11EdgeS004G035082F02LogP0_exact hBridge19
theorem q11EdgeS004G035082F02LogP2_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F02LogP2 := by
  have hBridge1 : q11EdgeS004G035082F02LogP2 = N3.frac (1859397336191328811810570885046421503669485681) (33548442579168242410111010660416422934058127638641) := rfl
  have hBridge2 : q11EdgeS004G035082F02LogP1 = N3.frac (43120729773408622262041) (5792101741092627113359129) := rfl
  have hBridge3 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt4 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge8 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge10 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge9.trans hBridge8
  have hInt11 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33548442579168242410111010660416422934058127638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43120729773408622262041 : Int) * (43120729773408622262041 : Int) * (33548442579168242410111010660416422934058127638641 : Int) = (1859397336191328811810570885046421503669485681 : Int) * 5792101741092627113359129 * 5792101741092627113359129 := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogP1 * (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (1859397336191328811810570885046421503669485681) (33548442579168242410111010660416422934058127638641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33548442579168242410111010660416422934058127638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33548442579168242410111010660416422934058127638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1859397336191328811810570885046421503669485681 : Int) * 33548442579168242410111010660416422934058127638641 = (1859397336191328811810570885046421503669485681 : Int) * 33548442579168242410111010660416422934058127638641 := rfl
  have hBridge19 : (q11EdgeS004G035082F02LogP1 * (q11EdgeS004G035082F02LogY ^ 2)) = q11EdgeS004G035082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 1 q11EdgeS004G035082F02LogP1 q11EdgeS004G035082F02LogP2 q11EdgeS004G035082F02LogP1_exact hBridge19
theorem q11EdgeS004G035082F02LogP3_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F02LogP3 := by
  have hBridge1 : q11EdgeS004G035082F02LogP3 = N3.frac (80178570075302113865420308533599840492231464092415650233997279334921) (194315992673746402589316867720214379716837763072606238263219184394170503689) := rfl
  have hBridge2 : q11EdgeS004G035082F02LogP2 = N3.frac (1859397336191328811810570885046421503669485681) (33548442579168242410111010660416422934058127638641) := rfl
  have hBridge3 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt4 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge8 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge10 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge9.trans hBridge8
  have hInt11 : (33548442579168242410111010660416422934058127638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194315992673746402589316867720214379716837763072606238263219184394170503689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1859397336191328811810570885046421503669485681 : Int) * (43120729773408622262041 : Int) * (194315992673746402589316867720214379716837763072606238263219184394170503689 : Int) = (80178570075302113865420308533599840492231464092415650233997279334921 : Int) * 33548442579168242410111010660416422934058127638641 * 5792101741092627113359129 := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogP2 * (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (80178570075302113865420308533599840492231464092415650233997279334921) (194315992673746402589316867720214379716837763072606238263219184394170503689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194315992673746402589316867720214379716837763072606238263219184394170503689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194315992673746402589316867720214379716837763072606238263219184394170503689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80178570075302113865420308533599840492231464092415650233997279334921 : Int) * 194315992673746402589316867720214379716837763072606238263219184394170503689 = (80178570075302113865420308533599840492231464092415650233997279334921 : Int) * 194315992673746402589316867720214379716837763072606238263219184394170503689 := rfl
  have hBridge19 : (q11EdgeS004G035082F02LogP2 * (q11EdgeS004G035082F02LogY ^ 2)) = q11EdgeS004G035082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 2 q11EdgeS004G035082F02LogP2 q11EdgeS004G035082F02LogP3 q11EdgeS004G035082F02LogP2_exact hBridge19
theorem q11EdgeS004G035082F02LogP4_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F02LogP4 := by
  have hBridge1 : q11EdgeS004G035082F02LogP4 = N3.frac (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761) (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881) := rfl
  have hBridge2 : q11EdgeS004G035082F02LogP3 = N3.frac (80178570075302113865420308533599840492231464092415650233997279334921) (194315992673746402589316867720214379716837763072606238263219184394170503689) := rfl
  have hBridge3 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt4 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge8 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge10 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge9.trans hBridge8
  have hInt11 : (194315992673746402589316867720214379716837763072606238263219184394170503689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80178570075302113865420308533599840492231464092415650233997279334921 : Int) * (43120729773408622262041 : Int) * (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 : Int) = (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761 : Int) * 194315992673746402589316867720214379716837763072606238263219184394170503689 * 5792101741092627113359129 := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogP3 * (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761) (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761 : Int) * 1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 = (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761 : Int) * 1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 := rfl
  have hBridge19 : (q11EdgeS004G035082F02LogP3 * (q11EdgeS004G035082F02LogY ^ 2)) = q11EdgeS004G035082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 3 q11EdgeS004G035082F02LogP3 q11EdgeS004G035082F02LogP4 q11EdgeS004G035082F02LogP3_exact hBridge19
theorem q11EdgeS004G035082F02LogP5_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F02LogP5 := by
  have hBridge1 : q11EdgeS004G035082F02LogP5 = N3.frac (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201) (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649) := rfl
  have hBridge2 : q11EdgeS004G035082F02LogP4 = N3.frac (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761) (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881) := rfl
  have hBridge3 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt4 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge8 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge10 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge9.trans hBridge8
  have hInt11 : (1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3457358453835409461997848394817801609503635971371860360281477049888931442546208163064033761 : Int) * (43120729773408622262041 : Int) * (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 : Int) = (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201 : Int) * 1125497999487748712910951925821834427565756221629137411507974408444689137545782132807761978676326881 * 5792101741092627113359129 := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogP4 * (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201) (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201 : Int) * 6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 = (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201 : Int) * 6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 := rfl
  have hBridge19 : (q11EdgeS004G035082F02LogP4 * (q11EdgeS004G035082F02LogY ^ 2)) = q11EdgeS004G035082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 4 q11EdgeS004G035082F02LogP4 q11EdgeS004G035082F02LogP5 q11EdgeS004G035082F02LogP4_exact hBridge19
theorem q11EdgeS004G035082F02LogP6_exact : (q11EdgeS004G035082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F02LogP6 := by
  have hBridge1 : q11EdgeS004G035082F02LogP6 = N3.frac (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241) (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721) := rfl
  have hBridge2 : q11EdgeS004G035082F02LogP5 = N3.frac (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201) (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649) := rfl
  have hBridge3 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hInt4 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge8 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge10 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge9.trans hBridge8
  have hInt11 : (6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149083819617646540461709332627025252411496186338218500985824179983954450781356359839152520311688351113949812766201 : Int) * (43120729773408622262041 : Int) * (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 : Int) = (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241 : Int) * 6518998922429258059006058440724393054207018932837601850132129627761656191172274874966189844571402570574274293071375149446649 * 5792101741092627113359129 := rfl
  have hBridge15 : (q11EdgeS004G035082F02LogP5 * (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241) (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241 : Int) * 37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 = (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241 : Int) * 37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 := rfl
  have hBridge19 : (q11EdgeS004G035082F02LogP5 * (q11EdgeS004G035082F02LogY ^ 2)) = q11EdgeS004G035082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02LogY ^ 2) 5 q11EdgeS004G035082F02LogP5 q11EdgeS004G035082F02LogP6 q11EdgeS004G035082F02LogP5_exact hBridge19
def q11EdgeS004G035082F02LogPositive : QI := ⟨((3238704707263 : Rat) / 1099511627776), ((3238704707265 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082F02LogPositive_exact : logPos q11EdgeS004G035082F02LogArgument q11EdgeS004G035082F02LogK = q11EdgeS004G035082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082F02LogArgument q11EdgeS004G035082F02LogK q11EdgeS004G035082F02LogDown q11EdgeS004G035082F02LogUp q11EdgeS004G035082F02LogY q11EdgeS004G035082F02LogH0 q11EdgeS004G035082F02LogP6 q11EdgeS004G035082F02LogPositive
    q11EdgeS004G035082F02LogDown_exact q11EdgeS004G035082F02LogUp_exact q11EdgeS004G035082F02LogY_exact q11EdgeS004G035082F02LogH0_exact q11EdgeS004G035082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F02LogDown = N3.frac (1307166942597) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F02LogUp = N3.frac (653583471299) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082F02LogY = N3.frac (207655314821) (2406678570373) := rfl
  have hBridge7 : q11EdgeS004G035082F02LogH0 = N3.frac (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636) (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255) := rfl
  have hBridge8 : q11EdgeS004G035082F02LogP6 = N3.frac (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241) (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1307166942597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307166942596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2406678570373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2406678570372 rfl
  have hInt15 : (0 : Int) * 2406678570373 ≤ (207655314821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207655314821 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207655314821 : Int) * (3234948256366737097791354724372225963824573997023648657350284742947881642656269878848410266114451001214730292289383445466111636 : Int) * (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) = (671754198605479809674403629061600264106542070568156078924167333970835422100834344381806162745364711074823472267957268204251096860311357156 : Int) * 2406678570373 * 3226904466602482739207998928158574561832474371754612915815404165742019814630276063108263973062844272434265775070330698976091255 := rfl
  have hBridge21 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0) = N3.frac (671754198605479809674403629061600264106542070568156078924167333970835422100834344381806162745364711074823472267957268204251096860311357156) (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (671754198605479809674403629061600264106542070568156078924167333970835422100834344381806162745364711074823472267957268204251096860311357156 : Int) * (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) = (1343508397210959619348807258123200528213084141136312157848334667941670844201668688763612325490729422149646944535914536408502193720622714312 : Int) * 1 * 7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) = N3.frac (1343508397210959619348807258123200528213084141136312157848334667941670844201668688763612325490729422149646944535914536408502193720622714312) (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90873066189674825410361972575210773846149986696903657433780852355815034562386988893786749849440179857103229403222786133802760029280841810087021704864231862022933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207655314821 : Int) * (6428603099320131621083553926966389806126739193319588925053626253340359012983253681801633209359803191542741699379310563445046472090076241 : Int) * (90873066189674825410361972575210773846149986696903657433780852355815034562386988893786749849440179857103229403222786133802760029280841810087021704864231862022933 : Int) = (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * 2406678570373 * 37758705008783465605083166508818314170787150654355994967664529556548203708729790580397505248468602269319430037874413253979156795145525530439962608721 := rfl
  have hBridge31 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) = N3.frac (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861) (90873066189674825410361972575210773846149986696903657433780852355815034562386988893786749849440179857103229403222786133802760029280841810087021704864231862022933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2406678570373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (207655314821 : Int) * (207655314821 : Int) * (5792101741092627113359129 : Int) = (43120729773408622262041 : Int) * 2406678570373 * 2406678570373 := rfl
  have hBridge36 : (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) = N3.frac (43120729773408622262041) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082F02LogY ^ 2) = (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogY) := pow_two q11EdgeS004G035082F02LogY
  have hBridge38 : (q11EdgeS004G035082F02LogY ^ 2) = N3.frac (43120729773408622262041) (5792101741092627113359129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5792101741092627113359129 - (43120729773408622262041 : Int) * 1) * (5792101741092627113359129 : Int) = (5748981011319218491097088 : Int) * 1 * 5792101741092627113359129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2)) = N3.frac (5748981011319218491097088) (5792101741092627113359129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (90873066189674825410361972575210773846149986696903657433780852355815034562386988893786749849440179857103229403222786133802760029280841810087021704864231862022933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5792101741092627113359129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90196539238663973177380726886134387501307434008302949079861755533547223455071134501446062493369487924368916640225890407908798287465549961867768880107027511115776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5748981011319218491097088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * 5792101741092627113359129 * (90196539238663973177380726886134387501307434008302949079861755533547223455071134501446062493369487924368916640225890407908798287465549961867768880107027511115776 : Int) = (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * 90873066189674825410361972575210773846149986696903657433780852355815034562386988893786749849440179857103229403222786133802760029280841810087021704864231862022933 * (5748981011319218491097088 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))) = N3.frac (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861) (90196539238663973177380726886134387501307434008302949079861755533547223455071134501446062493369487924368916640225890407908798287465549961867768880107027511115776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90196539238663973177380726886134387501307434008302949079861755533547223455071134501446062493369487924368916640225890407908798287465549961867768880107027511115776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * (45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 : Int) = (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * 1 * 90196539238663973177380726886134387501307434008302949079861755533547223455071134501446062493369487924368916640225890407908798287465549961867768880107027511115776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2)))) = N3.frac (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861) (45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G035082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G035082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G035082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((653583471299 : Int) * 1099511627776 - (1307166942597 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G035082F02LogUp - q11EdgeS004G035082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1307166942597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1307166942597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1307166942597 : Int) = (1 : Int) * 1099511627776 * (1307166942597 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082F02LogUp - q11EdgeS004G035082F02LogDown) / q11EdgeS004G035082F02LogDown) = N3.frac (1) (1307166942597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1343508397210959619348807258123200528213084141136312157848334667941670844201668688763612325490729422149646944535914536408502193720622714312 : Int) * 45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 - (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * 7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115) * (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) = (1287300710685400558632264450264653794751055302294940202376871723327913713449272082172830150682779470856103365971008784130031338749583378856030259514828460247323511 : Int) * 7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 * 45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) = N3.frac (1287300710685400558632264450264653794751055302294940202376871723327913713449272082172830150682779470856103365971008784130031338749583378856030259514828460247323511) (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1287300710685400558632264450264653794751055302294940202376871723327913713449272082172830150682779470856103365971008784130031338749583378856030259514828460247323511 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520) * (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 : Int) = (2090332801593308977548339536723693218494614817044446577442797865468118547632594061893637653800112548658965738000959475452788655744914558529386091570088365838433249723515168928711 : Int) * 7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogK : Rat) * L2.lo)) = N3.frac (2090332801593308977548339536723693218494614817044446577442797865468118547632594061893637653800112548658965738000959475452788655744914558529386091570088365838433249723515168928711) (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1343508397210959619348807258123200528213084141136312157848334667941670844201668688763612325490729422149646944535914536408502193720622714312 : Int) * 45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 + (1334933600448578262839262471849736516677053181814938818298315733945062953706202369695425502561578535602408592262095275346112019494840171694747267861 : Int) * 7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115) * (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) = (1287300710685841086720412481091390751366765715345443629926870653137952157641473952947553197464778961271948686887757578965477830190447595822463556771487726845717641 : Int) * 7766121828413111283289515854706794559912504312139553143802617899179192990207831265123719465412787035667230088164186270140113116490987388115 * 45098269619331986588690363443067193750653717004151474539930877766773611727535567250723031246684743962184458320112945203954399143732774980933884440053513755557888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) = N3.frac (1287300710685841086720412481091390751366765715345443629926870653137952157641473952947553197464778961271948686887757578965477830190447595822463556771487726845717641) (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1307166942597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1287300710685841086720412481091390751366765715345443629926870653137952157641473952947553197464778961271948686887757578965477830190447595822463556771487726845717641 : Int) * 1307166942597 + (1 : Int) * 7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520) * (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) = (1287300710691533714222455964660770943263621467077294709375122105987562607383325064906868838386684912076911080224658449581810182482066413046667406006380933729905801 : Int) * 7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 * 1307166942597 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogUp - q11EdgeS004G035082F02LogDown) / q11EdgeS004G035082F02LogDown)) = N3.frac (1287300710691533714222455964660770943263621467077294709375122105987562607383325064906868838386684912076911080224658449581810182482066413046667406006380933729905801) (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1287300710691533714222455964660770943263621467077294709375122105987562607383325064906868838386684912076911080224658449581810182482066413046667406006380933729905801 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520) * (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 : Int) = (2090332801593893880847667041105338064424819380629230022312190435571038018145976722002214358916773517020465993097057573870721222027545247962030654284323300165558670649650739366969 : Int) * 7441214487189777787133909968106086968857863305684993299088594831517645935043368596369300155702982753760435622818635958652475858715907871854090932608829769667051520 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogUp - q11EdgeS004G035082F02LogDown) / q11EdgeS004G035082F02LogDown)) + ((q11EdgeS004G035082F02LogK : Rat) * L2.hi)) = N3.frac (2090332801593893880847667041105338064424819380629230022312190435571038018145976722002214358916773517020465993097057573870721222027545247962030654284323300165558670649650739366969) (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3238704707263 : Int) * 709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 ≤ (2090332801593308977548339536723693218494614817044446577442797865468118547632594061893637653800112548658965738000959475452788655744914558529386091570088365838433249723515168928711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464562465368657243197587283233252023042570380720366751639718263718652714604693226191531055582278948463077292172909695976509626058749215330780940306777125247665333434649711476736 rfl
  have hInt114 : (2090332801593308977548339536723693218494614817044446577442797865468118547632594061893637653800112548658965738000959475452788655744914558529386091570088365838433249723515168928711 : Int) * 1099511627776 < ((3238704707263 : Int)+1) * 709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245087048561642304678189958292978499957943011316547434751024498991694073328977637567443034584097428047584369243967665192587879388248224230499399183048101504334666565350288523263 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogK : Rat) * L2.lo))) = N3.frac (3238704707263) 1099511627776 := root129_rdn_cert (3238704707263 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3238704707265 : Int)-1) * 709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 < (2090332801593893880847667041105338064424819380629230022312190435571038018145976722002214358916773517020465993097057573870721222027545247962030654284323300165558670649650739366969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398020930173495004111906926746970091810996241486033039470154375021708934625136303807206266493483662102475128435318636823694734151896838133669969319082731900159847258008997330943 rfl
  have hInt118 : (2090332801593893880847667041105338064424819380629230022312190435571038018145976722002214358916773517020465993097057573870721222027545247962030654284323300165558670649650739366969 : Int) * 1099511627776 ≤ (3238704707265 : Int) * 709649513930299547875777241526230523000513392036914186390742762710346787933670863758974090166376376510661661416877361169097505446997439561280339489825226752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311628583756804543763870314779260431189517150550881146920588387688637853308534559951767823672892714408186532981558724345402771295100601427610370170742494851840152741991002669056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogUp - q11EdgeS004G035082F02LogDown) / q11EdgeS004G035082F02LogDown)) + ((q11EdgeS004G035082F02LogK : Rat) * L2.hi))) = N3.frac (3238704707265) 1099511627776 := root129_rup_cert (3238704707265 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082F02LogPositive.lo = N3.frac (3238704707263) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G035082F02LogPositive.hi = N3.frac (3238704707265) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3238704707263 : Int) * 1099511627776 = (3238704707263 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogK : Rat) * L2.lo))) = q11EdgeS004G035082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3238704707265 : Int) * 1099511627776 = (3238704707265 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082F02LogY * q11EdgeS004G035082F02LogP6) / ((1 : Rat) - (q11EdgeS004G035082F02LogY ^ 2))))) + ((q11EdgeS004G035082F02LogUp - q11EdgeS004G035082F02LogDown) / q11EdgeS004G035082F02LogDown)) + ((q11EdgeS004G035082F02LogK : Rat) * L2.hi))) = q11EdgeS004G035082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082F02LogValue : QI := ⟨((3238704707263 : Rat) / 1099511627776), ((3238704707265 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G035082F02LogValue_exact : logI q11EdgeS004G035082F02LogArgument = q11EdgeS004G035082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082F02LogArgument q11EdgeS004G035082F02LogK q11EdgeS004G035082F02LogPositive q11EdgeS004G035082F02LogValue q11EdgeS004G035082F02LogK_exact q11EdgeS004G035082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F02LogArgument = N3.frac (21139132261995036337696280028142123241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (21139132261995036337696280028142123241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21139132261995036337696280028142123240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F02LogPositive.lo = N3.frac (3238704707263) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082F02LogPositive.hi = N3.frac (3238704707265) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G035082F02LogValue.lo = N3.frac (3238704707263) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082F02LogValue.hi = N3.frac (3238704707265) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3238704707263 : Int) * 1099511627776 = (3238704707263 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082F02LogPositive.lo = q11EdgeS004G035082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3238704707265 : Int) * 1099511627776 = (3238704707265 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G035082F02LogPositive.hi = q11EdgeS004G035082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082F02AtanMagnitude : Rat := ((4474474162299142829 : Rat) / 1057456019375000000)
def q11EdgeS004G035082F02AtanReduced : Rat := ((1057456019375000000 : Rat) / 4474474162299142829)
def q11EdgeS004G035082F02AtanRatio : Rat := ((-244650084799142829 : Rat) / 18955352668571571316)
def q11EdgeS004G035082F02AtanDown : Rat := ((-14191010723 : Rat) / 1099511627776)
def q11EdgeS004G035082F02AtanUp : Rat := ((-7095505361 : Rat) / 549755813888)
def q11EdgeS004G035082F02AtanIndex : Nat := 1
theorem q11EdgeS004G035082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082F02AtanArgument = q11EdgeS004G035082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082F02AtanArgument = N3.frac (4474474162299142829) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (4474474162299142829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4474474162299142829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082F02AtanMagnitude = N3.frac (4474474162299142829) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4474474162299142829 : Int) * 1057456019375000000 = (4474474162299142829 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082F02AtanArgument = q11EdgeS004G035082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082F02AtanMagnitude = q11EdgeS004G035082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G035082F02AtanMagnitude = N3.frac (4474474162299142829) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (4474474162299142829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3417018142924142828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (4474474162299142829 : Int) = (1057456019375000000 : Int) * 1 * (4474474162299142829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082F02AtanMagnitude) = N3.frac (1057456019375000000) (4474474162299142829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082F02AtanReduced = N3.frac (1057456019375000000) (4474474162299142829) := rfl
  have hInt14 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 4474474162299142829 = (1057456019375000000 : Int) * 4474474162299142829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082F02AtanMagnitude) = q11EdgeS004G035082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082F02AtanIndex_exact : atIdx q11EdgeS004G035082F02AtanReduced = q11EdgeS004G035082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G035082F02AtanReduced = N3.frac (1057456019375000000) (4474474162299142829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4474474162299142829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474474162299142828 rfl
  have hInt12 : (1 : Int) * 4474474162299142829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3985173992700857171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4474474162299142829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474474162299142828 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1057456019375000000 : Int) * 8 < (3 : Int) * 4474474162299142829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4963774331897428486 rfl
  have hBridge25 : q11EdgeS004G035082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G035082F02AtanIndex]
theorem q11EdgeS004G035082F02AtanRatio_exact : (q11EdgeS004G035082F02AtanReduced - (q11EdgeS004G035082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082F02AtanReduced * ((q11EdgeS004G035082F02AtanIndex : Rat) / 4)) = q11EdgeS004G035082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G035082F02AtanReduced = N3.frac (1057456019375000000) (4474474162299142829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G035082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G035082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17897896649196571316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 4 - (1 : Int) * 4474474162299142829) * (17897896649196571316 : Int) = (-244650084799142829 : Int) * 4474474162299142829 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082F02AtanReduced - ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-244650084799142829) (17897896649196571316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (1 : Int) * (4474474162299142829 : Int) = (264364004843750000 : Int) * 4474474162299142829 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082F02AtanReduced * ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (264364004843750000) (4474474162299142829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4474474162299142829 + (264364004843750000 : Int) * 1) * (4474474162299142829 : Int) = (4738838167142892829 : Int) * 1 * 4474474162299142829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082F02AtanReduced * ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4738838167142892829) (4474474162299142829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17897896649196571316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4474474162299142829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18955352668571571316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4738838167142892829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-244650084799142829 : Int) * 4474474162299142829 * (18955352668571571316 : Int) = (-244650084799142829 : Int) * 17897896649196571316 * (4738838167142892829 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082F02AtanReduced - ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F02AtanReduced * ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-244650084799142829) (18955352668571571316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082F02AtanRatio = N3.frac (-244650084799142829) (18955352668571571316) := rfl
  have hInt35 : (18955352668571571316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (18955352668571571316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-244650084799142829 : Int) * 18955352668571571316 = (-244650084799142829 : Int) * 18955352668571571316 := rfl
  have hBridge38 : ((q11EdgeS004G035082F02AtanReduced - ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F02AtanReduced * ((q11EdgeS004G035082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082F02AtanDown_exact : rdn q11EdgeS004G035082F02AtanRatio = q11EdgeS004G035082F02AtanDown := by
  have hBridge1 : q11EdgeS004G035082F02AtanRatio = N3.frac (-244650084799142829) (18955352668571571316) := rfl
  have hInt2 : 0 < (18955352668571571316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14191010723 : Int) * 18955352668571571316 ≤ (-244650084799142829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4903867715007603164 rfl
  have hInt4 : (-244650084799142829 : Int) * 1099511627776 < ((-14191010723 : Int)+1) * 18955352668571571316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14051484953563968151 rfl
  have hBridge5 : (rdn q11EdgeS004G035082F02AtanRatio) = N3.frac (-14191010723) 1099511627776 := root129_rdn_cert (-14191010723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14191010723 : Int) * 1099511627776 = (-14191010723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082F02AtanRatio) = q11EdgeS004G035082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082F02AtanUp_exact : rup q11EdgeS004G035082F02AtanRatio = q11EdgeS004G035082F02AtanUp := by
  have hBridge1 : q11EdgeS004G035082F02AtanRatio = N3.frac (-244650084799142829) (18955352668571571316) := rfl
  have hInt2 : 0 < (18955352668571571316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14191010722 : Int)-1) * 18955352668571571316 < (-244650084799142829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4903867715007603163 rfl
  have hInt4 : (-244650084799142829 : Int) * 1099511627776 ≤ (-14191010722 : Int) * 18955352668571571316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14051484953563968152 rfl
  have hBridge5 : (rup q11EdgeS004G035082F02AtanRatio) = N3.frac (-14191010722) 1099511627776 := root129_rup_cert (-14191010722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F02AtanUp = N3.frac (-7095505361) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14191010722 : Int) * 549755813888 = (-7095505361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082F02AtanRatio) = q11EdgeS004G035082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082F02AtanH0 : Rat := ((8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G035082F02AtanH1 : Rat := ((2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G035082F02AtanH2 : Rat := ((1224279344289222964045575864370231996211652199654605512756224544741060228413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082F02AtanH3 : Rat := ((144669918287242781352066303937447969538253994021999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082F02AtanH4 : Rat := ((13296371552692858212923375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F02AtanP1 : Rat := ((201384785340300982729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082F02AtanP2 : Rat := ((40555831766559105600141515376323156287441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082F02AtanP3 : Rat := ((8167327474605865076628854798226477923501738328480227500606489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082F02AtanP4 : Rat := ((1644775490277444664073848125861037816165961464083314830082352384371744650214328481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082F02AtanP5 : Rat := ((331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082F02AtanP6 : Rat := ((66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082F02AtanH6_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 6 0 = q11EdgeS004G035082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082F02AtanH5_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 5 1 = q11EdgeS004G035082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-201384785340300982729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH6)) = q11EdgeS004G035082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F02AtanDown ^ 2) 5 0 q11EdgeS004G035082F02AtanH6 q11EdgeS004G035082F02AtanH5 q11EdgeS004G035082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_11a1759a89bba747 : q11EdgeS004G035082F02AtanH4 = N3.frac (13296371552692858212923375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanH4_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 4 2 = q11EdgeS004G035082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH4 = N3.frac (13296371552692858212923375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11a1759a89bba747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-201384785340300982729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-201384785340300982729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH5) = N3.frac (-201384785340300982729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-201384785340300982729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296371552692858212923375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH5)) = N3.frac (13296371552692858212923375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296371552692858212923375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296371552692858212923375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH5)) = q11EdgeS004G035082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F02AtanDown ^ 2) 4 1 q11EdgeS004G035082F02AtanH5 q11EdgeS004G035082F02AtanH4 q11EdgeS004G035082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c528439bfedff73 : q11EdgeS004G035082F02AtanH3 = N3.frac (144669918287242781352066303937447969538253994021999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanH3_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 3 3 = q11EdgeS004G035082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH3 = N3.frac (144669918287242781352066303937447969538253994021999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c528439bfedff73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F02AtanH4 = N3.frac (13296371552692858212923375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11a1759a89bba747
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-201384785340300982729 : Int) * (13296371552692858212923375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2677686930943935728356357352007058240475390375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH4) = N3.frac (-2677686930943935728356357352007058240475390375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2677686930943935728356357352007058240475390375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144669918287242781352066303937447969538253994021999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH4)) = N3.frac (144669918287242781352066303937447969538253994021999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144669918287242781352066303937447969538253994021999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144669918287242781352066303937447969538253994021999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH4)) = q11EdgeS004G035082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F02AtanDown ^ 2) 3 2 q11EdgeS004G035082F02AtanH4 q11EdgeS004G035082F02AtanH3 q11EdgeS004G035082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d10f137ae5079b6 : q11EdgeS004G035082F02AtanH2 = N3.frac (1224279344289222964045575864370231996211652199654605512756224544741060228413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanH2_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 2 4 = q11EdgeS004G035082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH2 = N3.frac (1224279344289222964045575864370231996211652199654605512756224544741060228413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d10f137ae5079b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F02AtanH3 = N3.frac (144669918287242781352066303937447969538253994021999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c528439bfedff73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-201384785340300982729 : Int) * (144669918287242781352066303937447969538253994021999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-29134320439475271129860728922107051358828176039685044409710550945055271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH3) = N3.frac (-29134320439475271129860728922107051358828176039685044409710550945055271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-29134320439475271129860728922107051358828176039685044409710550945055271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224279344289222964045575864370231996211652199654605512756224544741060228413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH3)) = N3.frac (1224279344289222964045575864370231996211652199654605512756224544741060228413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224279344289222964045575864370231996211652199654605512756224544741060228413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224279344289222964045575864370231996211652199654605512756224544741060228413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH3)) = q11EdgeS004G035082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F02AtanDown ^ 2) 2 3 q11EdgeS004G035082F02AtanH3 q11EdgeS004G035082F02AtanH2 q11EdgeS004G035082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_53f24dc43fcb3953 : q11EdgeS004G035082F02AtanH1 = N3.frac (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanH1_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 1 5 = q11EdgeS004G035082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH1 = N3.frac (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53f24dc43fcb3953
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F02AtanH2 = N3.frac (1224279344289222964045575864370231996211652199654605512756224544741060228413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d10f137ae5079b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-201384785340300982729 : Int) * (1224279344289222964045575864370231996211652199654605512756224544741060228413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-246551232946249608427819334315892031147117957726764454069443807716165452758176320771321108079077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH2) = N3.frac (-246551232946249608427819334315892031147117957726764454069443807716165452758176320771321108079077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-246551232946249608427819334315892031147117957726764454069443807716165452758176320771321108079077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH2)) = N3.frac (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH2)) = q11EdgeS004G035082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F02AtanDown ^ 2) 1 4 q11EdgeS004G035082F02AtanH2 q11EdgeS004G035082F02AtanH1 q11EdgeS004G035082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a290137a976aa273 : q11EdgeS004G035082F02AtanH0 = N3.frac (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanH0_exact : hsum (-q11EdgeS004G035082F02AtanDown ^ 2) 0 6 = q11EdgeS004G035082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge8 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (-201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F02AtanH0 = N3.frac (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a290137a976aa273
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F02AtanH1 = N3.frac (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53f24dc43fcb3953
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-201384785340300982729 : Int) * (2466818475255704895557822251291516800334976605364207184834763613226947617823881658955749889303666203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-496779709112858701758929234666501301916953548266306925810068248736764605285265713004719460959233129258091929383484007987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH1) = N3.frac (-496779709112858701758929234666501301916953548266306925810068248736764605285265713004719460959233129258091929383484007987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-496779709112858701758929234666501301916953548266306925810068248736764605285265713004719460959233129258091929383484007987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH1)) = N3.frac (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F02AtanDown ^ 2)) * q11EdgeS004G035082F02AtanH1)) = q11EdgeS004G035082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F02AtanDown ^ 2) 0 5 q11EdgeS004G035082F02AtanH1 q11EdgeS004G035082F02AtanH0 q11EdgeS004G035082F02AtanH1_exact hBridge33
theorem q11EdgeS004G035082F02AtanP0_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aada125febac96da : q11EdgeS004G035082F02AtanP1 = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanP1_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP1 = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aada125febac96da
  have hBridge2 : q11EdgeS004G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge10 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (201384785340300982729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02AtanP0 * (q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201384785340300982729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (201384785340300982729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F02AtanP0 * (q11EdgeS004G035082F02AtanDown ^ 2)) = q11EdgeS004G035082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02AtanDown ^ 2) 0 q11EdgeS004G035082F02AtanP0 q11EdgeS004G035082F02AtanP1 q11EdgeS004G035082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4069a71a0afeafe9 : q11EdgeS004G035082F02AtanP2 = N3.frac (40555831766559105600141515376323156287441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanP2_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP2 = N3.frac (40555831766559105600141515376323156287441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4069a71a0afeafe9
  have hBridge2 : q11EdgeS004G035082F02AtanP1 = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aada125febac96da
  have hBridge3 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge10 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (201384785340300982729 : Int) * (201384785340300982729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (40555831766559105600141515376323156287441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02AtanP1 * (q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (40555831766559105600141515376323156287441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40555831766559105600141515376323156287441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (40555831766559105600141515376323156287441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F02AtanP1 * (q11EdgeS004G035082F02AtanDown ^ 2)) = q11EdgeS004G035082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02AtanDown ^ 2) 1 q11EdgeS004G035082F02AtanP1 q11EdgeS004G035082F02AtanP2 q11EdgeS004G035082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e45d3b8aca546689 : q11EdgeS004G035082F02AtanP3 = N3.frac (8167327474605865076628854798226477923501738328480227500606489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanP3_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP3 = N3.frac (8167327474605865076628854798226477923501738328480227500606489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e45d3b8aca546689
  have hBridge2 : q11EdgeS004G035082F02AtanP2 = N3.frac (40555831766559105600141515376323156287441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4069a71a0afeafe9
  have hBridge3 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge10 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40555831766559105600141515376323156287441 : Int) * (201384785340300982729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8167327474605865076628854798226477923501738328480227500606489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02AtanP2 * (q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (8167327474605865076628854798226477923501738328480227500606489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8167327474605865076628854798226477923501738328480227500606489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8167327474605865076628854798226477923501738328480227500606489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F02AtanP2 * (q11EdgeS004G035082F02AtanDown ^ 2)) = q11EdgeS004G035082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02AtanDown ^ 2) 2 q11EdgeS004G035082F02AtanP2 q11EdgeS004G035082F02AtanP3 q11EdgeS004G035082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f81db720d06a0ab7 : q11EdgeS004G035082F02AtanP4 = N3.frac (1644775490277444664073848125861037816165961464083314830082352384371744650214328481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanP4_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP4 = N3.frac (1644775490277444664073848125861037816165961464083314830082352384371744650214328481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f81db720d06a0ab7
  have hBridge2 : q11EdgeS004G035082F02AtanP3 = N3.frac (8167327474605865076628854798226477923501738328480227500606489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e45d3b8aca546689
  have hBridge3 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge10 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8167327474605865076628854798226477923501738328480227500606489 : Int) * (201384785340300982729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1644775490277444664073848125861037816165961464083314830082352384371744650214328481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02AtanP3 * (q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (1644775490277444664073848125861037816165961464083314830082352384371744650214328481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1644775490277444664073848125861037816165961464083314830082352384371744650214328481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1644775490277444664073848125861037816165961464083314830082352384371744650214328481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F02AtanP3 * (q11EdgeS004G035082F02AtanDown ^ 2)) = q11EdgeS004G035082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02AtanDown ^ 2) 3 q11EdgeS004G035082F02AtanP3 q11EdgeS004G035082F02AtanP4 q11EdgeS004G035082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_35cd85d45bedcabd : q11EdgeS004G035082F02AtanP5 = N3.frac (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanP5_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP5 = N3.frac (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35cd85d45bedcabd
  have hBridge2 : q11EdgeS004G035082F02AtanP4 = N3.frac (1644775490277444664073848125861037816165961464083314830082352384371744650214328481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f81db720d06a0ab7
  have hBridge3 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge10 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1644775490277444664073848125861037816165961464083314830082352384371744650214328481 : Int) * (201384785340300982729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02AtanP4 * (q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F02AtanP4 * (q11EdgeS004G035082F02AtanDown ^ 2)) = q11EdgeS004G035082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02AtanDown ^ 2) 4 q11EdgeS004G035082F02AtanP4 q11EdgeS004G035082F02AtanP5 q11EdgeS004G035082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_851afc73c00f41b4 : q11EdgeS004G035082F02AtanP6 = N3.frac (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanP6_exact : (q11EdgeS004G035082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G035082F02AtanP6 = N3.frac (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_851afc73c00f41b4
  have hBridge2 : q11EdgeS004G035082F02AtanP5 = N3.frac (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35cd85d45bedcabd
  have hBridge3 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14191010723 : Int) * (-14191010723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (201384785340300982729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F02AtanDown ^ 2) = (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanDown) := pow_two q11EdgeS004G035082F02AtanDown
  have hBridge10 : (q11EdgeS004G035082F02AtanDown ^ 2) = N3.frac (201384785340300982729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331232759042511499733896332996425838344657721895812308330141741029865324860093790793745927561113804649 : Int) * (201384785340300982729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F02AtanP5 * (q11EdgeS004G035082F02AtanDown ^ 2)) = N3.frac (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F02AtanP5 * (q11EdgeS004G035082F02AtanDown ^ 2)) = q11EdgeS004G035082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F02AtanDown ^ 2) 5 q11EdgeS004G035082F02AtanP5 q11EdgeS004G035082F02AtanP6 q11EdgeS004G035082F02AtanP5_exact hBridge19
def q11EdgeS004G035082F02AtanSeries : QI := ⟨((-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667 : Rat) / (45045 * 2 ^ 520)), ((-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G035082F02AtanShifted : QI := ⟨((3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082F02AtanPositive : QI := ⟨((19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082F02AtanValue : QI := ⟨((1471942160327 : Rat) / 1099511627776), ((1471942160329 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f4646c0b9259955 : q11EdgeS004G035082F02AtanSeries.lo = N3.frac (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce107cbe8a973b11 : q11EdgeS004G035082F02AtanSeries.hi = N3.frac (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanSeries_exact : atser q11EdgeS004G035082F02AtanRatio = q11EdgeS004G035082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082F02AtanRatio q11EdgeS004G035082F02AtanDown q11EdgeS004G035082F02AtanUp q11EdgeS004G035082F02AtanH0 q11EdgeS004G035082F02AtanP6 q11EdgeS004G035082F02AtanSeries
    q11EdgeS004G035082F02AtanDown_exact q11EdgeS004G035082F02AtanUp_exact q11EdgeS004G035082F02AtanH0_exact q11EdgeS004G035082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F02AtanDown = N3.frac (-14191010723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F02AtanUp = N3.frac (-7095505361) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082F02AtanH0 = N3.frac (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a290137a976aa273
  have hBridge7 : q11EdgeS004G035082F02AtanP6 = N3.frac (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_851afc73c00f41b4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14191010723 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14191010722 rfl
  have hBridge11 : q11EdgeS004G035082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14191010723 : Int) * (8946999047862025404456001001755769643250513618604993165032424602164607245683069473678716429654718352796146398956186580539853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-126966959426880792739133522197614868834485923336880990306316846172006950434571934360528631110106383332075010580665079771629757051843719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanH0) = N3.frac (-126966959426880792739133522197614868834485923336880990306316846172006950434571934360528631110106383332075010580665079771629757051843719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082F02AtanDown) = N3.frac (14191010723) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14191010723) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14191010723 : Int) * (66705238077451817648142994680502167334376793255832667481702613011306294470231333727244254408743150005959539392862828907121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) = N3.frac (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) / (13 : Rat)) = N3.frac (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-126966959426880792739133522197614868834485923336880990306316846172006950434571934360528631110106383332075010580665079771629757051843719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanH0) - (((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) / (13 : Rat))) = N3.frac (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-126966959426880792739133522197614868834485923336880990306316846172006950434571934360528631110106383332075010580665079771629757051843719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (946614748837386648760637878548338215666881399615875466526535187540566945064448461213914771554614066687369337428257314689068482058483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1995417261358549996045289496243701799361225753524538607518893154657871462175014034544287188991897067895188127099255644518199742670375770549731136902421316767477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanH0) + (((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) / (13 : Rat))) = N3.frac (-1995417261358549996045289496243701799361225753524538607518893154657871462175014034544287188991897067895188127099255644518199742670375770549731136902421316767477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7095505361 : Int) * 1099511627776 - (-14191010723 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082F02AtanUp - q11EdgeS004G035082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1995417261358549996045289496243701799361225753524538607518893154657871462175014034544287188991897067895188127099255644518199742670375770549731136902421316767477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanH0) + (((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F02AtanUp - q11EdgeS004G035082F02AtanDown)) = N3.frac (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082F02AtanSeries.lo = N3.frac (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f4646c0b9259955
  have hBridge53 : q11EdgeS004G035082F02AtanSeries.hi = N3.frac (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce107cbe8a973b11
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanH0) - (((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) / (13 : Rat))) = q11EdgeS004G035082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082F02AtanDown * q11EdgeS004G035082F02AtanH0) + (((-q11EdgeS004G035082F02AtanDown) * q11EdgeS004G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F02AtanUp - q11EdgeS004G035082F02AtanDown)) = q11EdgeS004G035082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e1ea76679dd409fb : q11EdgeS004G035082F02AtanShifted.lo = N3.frac (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9daac1c56a10931a : q11EdgeS004G035082F02AtanShifted.hi = N3.frac (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanShifted_exact : atanS q11EdgeS004G035082F02AtanReduced = q11EdgeS004G035082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082F02AtanReduced q11EdgeS004G035082F02AtanRatio q11EdgeS004G035082F02AtanIndex q11EdgeS004G035082F02AtanSeries q11EdgeS004G035082F02AtanShifted
    q11EdgeS004G035082F02AtanIndex_exact q11EdgeS004G035082F02AtanRatio_exact q11EdgeS004G035082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082F02AtanSeries.lo = N3.frac (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f4646c0b9259955
  have hBridge9 : q11EdgeS004G035082F02AtanSeries.hi = N3.frac (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce107cbe8a973b11
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1995417261358549996045296056283911242450701664745036947502727726145970800191997063433136845120826364523024339528622517993681886139884148372921932147001982054667 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G035082F02AtanSeries.lo) = N3.frac (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1995417261217930832596305626181117752145192577282093004182549529167420736928689164569150846633577879482693131258361240405835981342050316485257596090799475789557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G035082F02AtanSeries.hi) = N3.frac (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082F02AtanShifted.lo = N3.frac (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1ea76679dd409fb
  have hBridge21 : q11EdgeS004G035082F02AtanShifted.hi = N3.frac (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9daac1c56a10931a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G035082F02AtanSeries.lo) = q11EdgeS004G035082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G035082F02AtanSeries.hi) = q11EdgeS004G035082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8935940cbb9eed4c : q11EdgeS004G035082F02AtanPositive.lo = N3.frac (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82692abc5f75ce4a : q11EdgeS004G035082F02AtanPositive.hi = N3.frac (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F02AtanPositive_exact : atanP q11EdgeS004G035082F02AtanMagnitude = q11EdgeS004G035082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082F02AtanMagnitude q11EdgeS004G035082F02AtanReduced q11EdgeS004G035082F02AtanShifted q11EdgeS004G035082F02AtanPositive
    q11EdgeS004G035082F02AtanReduced_exact q11EdgeS004G035082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F02AtanMagnitude = N3.frac (4474474162299142829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (4474474162299142829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3417018142924142828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082F02AtanShifted.lo = N3.frac (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1ea76679dd409fb
  have hBridge24 : q11EdgeS004G035082F02AtanShifted.hi = N3.frac (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9daac1c56a10931a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3421909627158775797599077658206460616106438741346170178244843248995411014834338736578760483297583964830674718544341354080427146996222771749988160796560835637155546074725504283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F02AtanShifted.hi) = N3.frac (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3421909627145365309112004213772926298620928028821988306755120052005063605068190979488859628120334447207899458831754331488187937139763813397141395659303284206868433161176722149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F02AtanShifted.lo) = N3.frac (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082F02AtanPositive.lo = N3.frac (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8935940cbb9eed4c
  have hBridge46 : q11EdgeS004G035082F02AtanPositive.hi = N3.frac (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82692abc5f75ce4a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F02AtanShifted.hi) = q11EdgeS004G035082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F02AtanShifted.lo) = q11EdgeS004G035082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082F02AtanValue_exact : atanI q11EdgeS004G035082F02AtanArgument = q11EdgeS004G035082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082F02AtanArgument q11EdgeS004G035082F02AtanMagnitude q11EdgeS004G035082F02AtanPositive q11EdgeS004G035082F02AtanValue
    q11EdgeS004G035082F02AtanMagnitude_exact q11EdgeS004G035082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F02AtanArgument = N3.frac (4474474162299142829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (4474474162299142829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4474474162299142829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F02AtanPositive.lo = N3.frac (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8935940cbb9eed4c
  have hBridge10 : q11EdgeS004G035082F02AtanPositive.hi = N3.frac (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82692abc5f75ce4a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1471942160327 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7623297267539936315814502117325368236574341099713140896583408081687795792943593743278877603429246274231868189346349124948183895630994052681992171053466844872957197164899991552 rfl
  have hInt13 : (19739463351301721132373890969658937840822994072585756379642939077677206139350362916029845464402303386656002107453511740329802068463509323657115611182054108506329373657420507877 : Int) * 1099511627776 < ((1471942160327 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7121690725728234737659910872034552144585522996687844447644077885901238892961262789192812527452789001654300879306245214912835236479946700326726181472877347127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G035082F02AtanPositive.lo) = N3.frac (1471942160327) 1099511627776 := root129_rdn_cert (1471942160327 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1471942160329 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7623297381026624435997805212696793509049297420761956608443440681030574913207160785738110043884109817773315711267250486929196857725958337023188547986698586013317128443444330495 rfl
  have hInt17 : (19739463351315131620934689354058813013575876850056737853038461595149558475837648102957691493009077186941135817820508939301472123663231253709267471979866363701660078333601010971 : Int) * 1099511627776 ≤ (1471942160329 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7121690612241546617476607776663126872110566675639028735784045286558459772697695746733580086997925458112853357385343852931822274384982415985529804539645605986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G035082F02AtanPositive.hi) = N3.frac (1471942160329) 1099511627776 := root129_rup_cert (1471942160329 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082F02AtanValue.lo = N3.frac (1471942160327) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G035082F02AtanValue.hi = N3.frac (1471942160329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1471942160327 : Int) * 1099511627776 = (1471942160327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082F02AtanPositive.lo) = q11EdgeS004G035082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1471942160329 : Int) * 1099511627776 = (1471942160329 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082F02AtanPositive.hi) = q11EdgeS004G035082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082F02 : EV := ⟨⟨((1841478396719 : Rat) / 549755813888), ((3682956793445 : Rat) / 1099511627776)⟩, ⟨((3238704707263 : Rat) / 2199023255552), ((3238704707265 : Rat) / 2199023255552)⟩, ⟨((1471942160327 : Rat) / 1099511627776), ((1471942160329 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G035082F02AtU_exact : edge q11EdgeS004G035082F02U q11EdgeS004G035082Y = q11EdgeS004G035082F02 := by
  refine q11Edge082_exact q11EdgeS004G035082F02U q11EdgeS004G035082Y q11EdgeS004G035082F02LogArgument q11EdgeS004G035082F02AtanArgument q11EdgeS004G035082F02LogValue q11EdgeS004G035082F02AtanValue q11EdgeS004G035082F02
    q11EdgeS004G035082F02LogArgument_exact q11EdgeS004G035082F02AtanArgument_exact q11EdgeS004G035082F02LogValue_exact q11EdgeS004G035082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F02U = N3.frac (4474474162299142829) (1054187765894605000) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (1054187765894605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054187765894604999 rfl
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (4474474162299142829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4474474162299142829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082F02LogValue.lo = N3.frac (3238704707263) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082F02LogValue.hi = N3.frac (3238704707265) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3238704707263 : Int) * (2199023255552 : Int) = (3238704707263 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) = N3.frac (3238704707263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3238704707265 : Int) * (2199023255552 : Int) = (3238704707265 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) = N3.frac (3238704707265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082F02AtanValue.lo = N3.frac (1471942160327) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082F02AtanValue.hi = N3.frac (1471942160329) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3238704707263 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1039681451711 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) - (1 : Rat)) = N3.frac (1039681451711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4474474162299142829 : Int) * (1039681451711 : Int) * (2318183412920643920813096960000 : Int) = (4652027792702533441905655430419 : Int) * 1054187765894605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) - (1 : Rat))) = N3.frac (4652027792702533441905655430419) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (1471942160327 : Int) * (28977292661508049010163712 : Int) = (38912852440240686708390625 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.lo) = N3.frac (38912852440240686708390625) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4652027792702533441905655430419 : Int) * 28977292661508049010163712 + (38912852440240686708390625 : Int) * 2318183412920643920813096960000) * (2318183412920643920813096960000 : Int) = (7765055987921788378576905430419 : Int) * 2318183412920643920813096960000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.lo)) = N3.frac (7765055987921788378576905430419) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3238704707265 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1039681451713 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) - (1 : Rat)) = N3.frac (1039681451713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4474474162299142829 : Int) * (1039681451713 : Int) * (2318183412920643920813096960000 : Int) = (4652027792711482390230253716077 : Int) * 1054187765894605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) - (1 : Rat))) = N3.frac (4652027792711482390230253716077) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (1471942160329 : Int) * (28977292661508049010163712 : Int) = (38912852440293559509359375 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.hi) = N3.frac (38912852440293559509359375) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4652027792711482390230253716077 : Int) * 28977292661508049010163712 + (38912852440293559509359375 : Int) * 2318183412920643920813096960000) * (2318183412920643920813096960000 : Int) = (7765055987934967150979003716077 : Int) * 2318183412920643920813096960000 * 28977292661508049010163712 := rfl
  have hBridge77 : ((q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.hi)) = N3.frac (7765055987934967150979003716077) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2318183412920643920813096960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3682956793438 : Int) * 2318183412920643920813096960000 ≤ (7765055987921788378576905430419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287502554101446685022847238144 rfl
  have hInt80 : (7765055987921788378576905430419 : Int) * 1099511627776 < ((3682956793438 : Int)+1) * 2318183412920643920813096960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2030680858819197235790249721855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.lo))) = N3.frac (3682956793438) 1099511627776 := root129_rdn_cert (3682956793438 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2318183412920643920813096960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3682956793445 : Int)-1) * 2318183412920643920813096960000 < (7765055987934967150979003716077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868615572498094821910880714751 rfl
  have hInt84 : (7765055987934967150979003716077 : Int) * 1099511627776 ≤ (3682956793445 : Int) * 2318183412920643920813096960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1449567840422549098902216245248 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.hi))) = N3.frac (3682956793445) 1099511627776 := root129_rup_cert (3682956793445 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082F02.g.lo = N3.frac (1841478396719) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3682956793438 : Int) * 549755813888 = (1841478396719 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.lo))) = q11EdgeS004G035082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082F02.g.hi = N3.frac (3682956793445) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3682956793445 : Int) * 1099511627776 = (3682956793445 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F02AtanValue.hi))) = q11EdgeS004G035082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082F02.l.lo = N3.frac (3238704707263) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3238704707263 : Int) * 2199023255552 = (3238704707263 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.lo) = q11EdgeS004G035082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082F02.l.hi = N3.frac (3238704707265) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3238704707265 : Int) * 2199023255552 = (3238704707265 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F02LogValue.hi) = q11EdgeS004G035082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082F02.a.lo = N3.frac (1471942160327) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1471942160327 : Int) * 1099511627776 = (1471942160327 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082F02AtanValue.lo = q11EdgeS004G035082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082F02.a.hi = N3.frac (1471942160329) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1471942160329 : Int) * 1099511627776 = (1471942160329 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G035082F02AtanValue.hi = q11EdgeS004G035082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082F02_exact : edge (q11EdgeS004G035082X + frequencyEdge 2) q11EdgeS004G035082Y = q11EdgeS004G035082F02 := by
  rw [q11EdgeS004G035082F02U_exact]
  exact q11EdgeS004G035082F02AtU_exact

end Li2Lean.P0.Q11Data
end
