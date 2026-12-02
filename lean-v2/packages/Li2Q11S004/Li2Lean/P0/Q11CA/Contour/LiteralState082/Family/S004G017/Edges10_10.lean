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
def q11EdgeS004G017082F01U : Rat := ((1277942642837890120061 : Rat) / 354871197835153445000)
def q11EdgeS004G017082F01LogArgument : Rat := ((1702574522935781248713869185619836994643721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082F01AtanArgument : Rat := ((1277942642837890120061 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082F01U_exact : q11EdgeS004G017082X + frequencyEdge 1 = q11EdgeS004G017082F01U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 2 + (3 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (1277942642837890120061 : Int) * 354871197835153445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G017082X + frequencyEdge 1) = N3.frac (1277942642837890120061) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082F01U = N3.frac (1277942642837890120061) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277942642837890120061 : Int) * 354871197835153445000 = (1277942642837890120061 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X + frequencyEdge 1) = q11EdgeS004G017082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082F01LogArgument_exact : q11EdgeS004G017082F01U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082F01LogArgument := by
  have hBridge1 : q11EdgeS004G017082F01U = N3.frac (1277942642837890120061) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277942642837890120061 : Int) * (1277942642837890120061 : Int) * (125933567052956615109128606695368025000000 : Int) = (1633137398383491192174962935619836994643721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082F01U * q11EdgeS004G017082F01U) = N3.frac (1633137398383491192174962935619836994643721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01U ^ 2) = (q11EdgeS004G017082F01U * q11EdgeS004G017082F01U) := pow_two q11EdgeS004G017082F01U
  have hBridge8 : (q11EdgeS004G017082F01U ^ 2) = N3.frac (1633137398383491192174962935619836994643721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1633137398383491192174962935619836994643721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (1702574522935781248713869185619836994643721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082F01U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (1702574522935781248713869185619836994643721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082F01LogArgument = N3.frac (1702574522935781248713869185619836994643721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1702574522935781248713869185619836994643721 : Int) * 125933567052956615109128606695368025000000 = (1702574522935781248713869185619836994643721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082F01U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082F01AtanArgument_exact : q11EdgeS004G017082F01U / q11EdgeS004G017082Y = q11EdgeS004G017082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G017082F01U = N3.frac (1277942642837890120061) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1277942642837890120061 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (1277942642837890120061 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082F01U / q11EdgeS004G017082Y) = N3.frac (1277942642837890120061) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082F01AtanArgument = N3.frac (1277942642837890120061) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277942642837890120061 : Int) * 263509249462500000000 = (1277942642837890120061 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082F01U / q11EdgeS004G017082Y) = q11EdgeS004G017082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082F01LogK : Int := 4
def q11EdgeS004G017082F01LogDown : Rat := ((929061512813 : Rat) / 1099511627776)
def q11EdgeS004G017082F01LogUp : Rat := ((464530756407 : Rat) / 549755813888)
def q11EdgeS004G017082F01LogY : Rat := ((-170450114963 : Rat) / 2028573140589)
theorem q11EdgeS004G017082F01LogK_exact : logRed q11EdgeS004G017082F01LogArgument = q11EdgeS004G017082F01LogK := by
  have hBridge1 : q11EdgeS004G017082F01LogArgument = N3.frac (1702574522935781248713869185619836994643721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10993468190457949757162431155309439306681 : Int) * 1702574522935781248713869185619836994643721 + (-148627560528860566955339225562996890101794 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082F01LogArgument.num = (1702574522935781248713869185619836994643721 : Int) ∧ q11EdgeS004G017082F01LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (10993468190457949757162431155309439306681) (-148627560528860566955339225562996890101794) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1702574522935781248713869185619836994643721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1702574522935781248713869185619836994643721 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1702574522935781248713869185619836994643721 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1702574522935781248713869185619836994643721 : Int) * 1 * (2014937072847305841746057707125888400000000 : Int) = (1702574522935781248713869185619836994643721 : Int) * 125933567052956615109128606695368025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082F01LogArgument / pow2z (4 : Int)) = N3.frac (1702574522935781248713869185619836994643721) (2014937072847305841746057707125888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2014937072847305841746057707125888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014937072847305841746057707125888399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1702574522935781248713869185619836994643721 : Int) * 3 ≤ (4 : Int) * 2014937072847305841746057707125888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2952024722581879620842623271644042616068837 rfl
  have hBridge42 : (q11EdgeS004G017082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2014937072847305841746057707125888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014937072847305841746057707125888399999999 rfl
  have hInt45 : (2 : Int) * 2014937072847305841746057707125888400000000 ≤ (1702574522935781248713869185619836994643721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1077849423112732062649492142607734183931163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G017082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1702574522935781248713869185619836994643721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G017082F01LogDown_exact : rdn (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK) = q11EdgeS004G017082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogArgument = N3.frac (1702574522935781248713869185619836994643721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2014937072847305841746057707125888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1702574522935781248713869185619836994643721 : Int) * 1 * (2014937072847305841746057707125888400000000 : Int) = (1702574522935781248713869185619836994643721 : Int) * 125933567052956615109128606695368025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK) = N3.frac (1702574522935781248713869185619836994643721) (2014937072847305841746057707125888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2014937072847305841746057707125888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (929061512813 : Int) * 2014937072847305841746057707125888400000000 ≤ (1702574522935781248713869185619836994643721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551536403759471986818498355893400687594496 rfl
  have hInt18 : (1702574522935781248713869185619836994643721 : Int) * 1099511627776 < ((929061512813 : Int)+1) * 2014937072847305841746057707125888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463400669087833854927559351232487712405503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK)) = N3.frac (929061512813) 1099511627776 := root129_rdn_cert (929061512813 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F01LogDown = N3.frac (929061512813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (929061512813 : Int) * 1099511627776 = (929061512813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK)) = q11EdgeS004G017082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F01LogUp_exact : rup (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK) = q11EdgeS004G017082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogArgument = N3.frac (1702574522935781248713869185619836994643721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2014937072847305841746057707125888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1702574522935781248713869185619836994643721 : Int) * 1 * (2014937072847305841746057707125888400000000 : Int) = (1702574522935781248713869185619836994643721 : Int) * 125933567052956615109128606695368025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK) = N3.frac (1702574522935781248713869185619836994643721) (2014937072847305841746057707125888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2014937072847305841746057707125888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((929061512814 : Int)-1) * 2014937072847305841746057707125888400000000 < (1702574522935781248713869185619836994643721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551536403759471986818498355893400687594495 rfl
  have hInt18 : (1702574522935781248713869185619836994643721 : Int) * 1099511627776 ≤ (929061512814 : Int) * 2014937072847305841746057707125888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1463400669087833854927559351232487712405504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK)) = N3.frac (929061512814) 1099511627776 := root129_rup_cert (929061512814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082F01LogUp = N3.frac (464530756407) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (929061512814 : Int) * 549755813888 = (464530756407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082F01LogArgument / pow2z q11EdgeS004G017082F01LogK)) = q11EdgeS004G017082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082F01LogY_exact : logCoordinate q11EdgeS004G017082F01LogDown = q11EdgeS004G017082F01LogY := by
  have hBridge1 : q11EdgeS004G017082F01LogDown = N3.frac (929061512813) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((929061512813 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-170450114963 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082F01LogDown - (1 : Rat)) = N3.frac (-170450114963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((929061512813 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2028573140589 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082F01LogDown + (1 : Rat)) = N3.frac (2028573140589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-170450114963 : Int) * 1099511627776 * (2028573140589 : Int) = (-170450114963 : Int) * 1099511627776 * (2028573140589 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082F01LogDown - (1 : Rat)) / (q11EdgeS004G017082F01LogDown + (1 : Rat))) = N3.frac (-170450114963) (2028573140589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082F01LogDown = ((q11EdgeS004G017082F01LogDown - (1 : Rat)) / (q11EdgeS004G017082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082F01LogDown = N3.frac (-170450114963) (2028573140589) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt23 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-170450114963 : Int) * 2028573140589 = (-170450114963 : Int) * 2028573140589 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082F01LogDown = q11EdgeS004G017082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082F01LogH0 : Rat := ((455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532 : Rat) / 454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385)
def q11EdgeS004G017082F01LogH1 : Rat := ((36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163 : Rat) / 110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185)
def q11EdgeS004G017082F01LogH2 : Rat := ((5393012289048428967091039129297473408723426325844104305535353263217461739872 : Rat) / 26829016641945613999703637470092789923582699719744246682217982425976080964985)
def q11EdgeS004G017082F01LogH3 : Rat := ((187304129079878774636037396575169129000071900734375 : Rat) / 1303927391888386829643932664291003206576226011158557)
def q11EdgeS004G017082F01LogH4 : Rat := ((5058630892125378400039828 : Rat) / 45266198853910306351936131)
def q11EdgeS004G017082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F01LogP1 : Rat := ((29053241690899916491369 : Rat) / 4115108986719118759266921)
def q11EdgeS004G017082F01LogP2 : Rat := ((844090852749845038749930561638657891451494161 : Rat) / 16934121972576452333038086549233807877613324820241)
def q11EdgeS004G017082F01LogP3 : Rat := ((24523575554019060299452455850735659524388289368025924374019710396409 : Rat) / 69685757511547049349879577844396856944370648622712329044722032275262547961)
def q11EdgeS004G017082F01LogP4 : Rat := ((712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921 : Rat) / 286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081)
def q11EdgeS004G017082F01LogP5 : Rat := ((20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849 : Rat) / 1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601)
def q11EdgeS004G017082F01LogP6 : Rat := ((601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281 : Rat) / 4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521)
theorem q11EdgeS004G017082F01LogH6_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 6 0 = q11EdgeS004G017082F01LogH6 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082F01LogH5_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 5 1 = q11EdgeS004G017082F01LogH5 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29053241690899916491369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4115108986719118759266921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH6)) = q11EdgeS004G017082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 5 0 q11EdgeS004G017082F01LogH6 q11EdgeS004G017082F01LogH5 q11EdgeS004G017082F01LogH6_exact hBridge32
theorem q11EdgeS004G017082F01LogH4_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 4 2 = q11EdgeS004G017082F01LogH4 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH4 = N3.frac (5058630892125378400039828) (45266198853910306351936131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45266198853910306351936131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29053241690899916491369 : Int) * (1 : Int) * (45266198853910306351936131 : Int) = (29053241690899916491369 : Int) * 4115108986719118759266921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH5) = N3.frac (29053241690899916491369) (45266198853910306351936131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45266198853910306351936131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45266198853910306351936131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45266198853910306351936131 + (29053241690899916491369 : Int) * 9) * (45266198853910306351936131 : Int) = (5058630892125378400039828 : Int) * 9 * 45266198853910306351936131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH5)) = N3.frac (5058630892125378400039828) (45266198853910306351936131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45266198853910306351936131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45266198853910306351936131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5058630892125378400039828 : Int) * 45266198853910306351936131 = (5058630892125378400039828 : Int) * 45266198853910306351936131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH5)) = q11EdgeS004G017082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 4 1 q11EdgeS004G017082F01LogH5 q11EdgeS004G017082F01LogH4 q11EdgeS004G017082F01LogH5_exact hBridge32
theorem q11EdgeS004G017082F01LogH3_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 3 3 = q11EdgeS004G017082F01LogH3 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH3 = N3.frac (187304129079878774636037396575169129000071900734375) (1303927391888386829643932664291003206576226011158557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F01LogH4 = N3.frac (5058630892125378400039828) (45266198853910306351936131) := rfl
  have hInt19 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45266198853910306351936131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186275341698340975663418952041571886653746573022651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29053241690899916491369 : Int) * (5058630892125378400039828 : Int) * (186275341698340975663418952041571886653746573022651 : Int) = (146969625933971281802634933371034620903618244532 : Int) * 4115108986719118759266921 * 45266198853910306351936131 := rfl
  have hBridge23 : ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH4) = N3.frac (146969625933971281802634933371034620903618244532) (186275341698340975663418952041571886653746573022651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186275341698340975663418952041571886653746573022651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1303927391888386829643932664291003206576226011158557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186275341698340975663418952041571886653746573022651 + (146969625933971281802634933371034620903618244532 : Int) * 7) * (1303927391888386829643932664291003206576226011158557 : Int) = (187304129079878774636037396575169129000071900734375 : Int) * 7 * 186275341698340975663418952041571886653746573022651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH4)) = N3.frac (187304129079878774636037396575169129000071900734375) (1303927391888386829643932664291003206576226011158557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1303927391888386829643932664291003206576226011158557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1303927391888386829643932664291003206576226011158557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187304129079878774636037396575169129000071900734375 : Int) * 1303927391888386829643932664291003206576226011158557 = (187304129079878774636037396575169129000071900734375 : Int) * 1303927391888386829643932664291003206576226011158557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH4)) = q11EdgeS004G017082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 3 2 q11EdgeS004G017082F01LogH4 q11EdgeS004G017082F01LogH3 q11EdgeS004G017082F01LogH4_exact hBridge32
theorem q11EdgeS004G017082F01LogH2_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 2 4 = q11EdgeS004G017082F01LogH2 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH2 = N3.frac (5393012289048428967091039129297473408723426325844104305535353263217461739872) (26829016641945613999703637470092789923582699719744246682217982425976080964985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F01LogH3 = N3.frac (187304129079878774636037396575169129000071900734375) (1303927391888386829643932664291003206576226011158557) := rfl
  have hInt19 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1303927391888386829643932664291003206576226011158557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5365803328389122799940727494018557984716539943948849336443596485195216192997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29053241690899916491369 : Int) * (187304129079878774636037396575169129000071900734375 : Int) * (5365803328389122799940727494018557984716539943948849336443596485195216192997 : Int) = (5441792131861233430062327055783084801377276379050993818351355604449109375 : Int) * 4115108986719118759266921 * 1303927391888386829643932664291003206576226011158557 := rfl
  have hBridge23 : ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH3) = N3.frac (5441792131861233430062327055783084801377276379050993818351355604449109375) (5365803328389122799940727494018557984716539943948849336443596485195216192997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5365803328389122799940727494018557984716539943948849336443596485195216192997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26829016641945613999703637470092789923582699719744246682217982425976080964985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5365803328389122799940727494018557984716539943948849336443596485195216192997 + (5441792131861233430062327055783084801377276379050993818351355604449109375 : Int) * 5) * (26829016641945613999703637470092789923582699719744246682217982425976080964985 : Int) = (5393012289048428967091039129297473408723426325844104305535353263217461739872 : Int) * 5 * 5365803328389122799940727494018557984716539943948849336443596485195216192997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH3)) = N3.frac (5393012289048428967091039129297473408723426325844104305535353263217461739872) (26829016641945613999703637470092789923582699719744246682217982425976080964985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26829016641945613999703637470092789923582699719744246682217982425976080964985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26829016641945613999703637470092789923582699719744246682217982425976080964985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5393012289048428967091039129297473408723426325844104305535353263217461739872 : Int) * 26829016641945613999703637470092789923582699719744246682217982425976080964985 = (5393012289048428967091039129297473408723426325844104305535353263217461739872 : Int) * 26829016641945613999703637470092789923582699719744246682217982425976080964985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH3)) = q11EdgeS004G017082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 2 3 q11EdgeS004G017082F01LogH3 q11EdgeS004G017082F01LogH2 q11EdgeS004G017082F01LogH3_exact hBridge32
theorem q11EdgeS004G017082F01LogH1_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 1 5 = q11EdgeS004G017082F01LogH1 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH1 = N3.frac (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163) (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F01LogH2 = N3.frac (5393012289048428967091039129297473408723426325844104305535353263217461739872) (26829016641945613999703637470092789923582699719744246682217982425976080964985) := rfl
  have hInt19 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26829016641945613999703637470092789923582699719744246682217982425976080964985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29053241690899916491369 : Int) * (5393012289048428967091039129297473408723426325844104305535353263217461739872 : Int) * (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) = (156684489475717407592763377516512847549627530413512417946757816469698944430651728556679608411164768 : Int) * 4115108986719118759266921 * 26829016641945613999703637470092789923582699719744246682217982425976080964985 := rfl
  have hBridge23 : ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH2) = N3.frac (156684489475717407592763377516512847549627530413512417946757816469698944430651728556679608411164768) (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 + (156684489475717407592763377516512847549627530413512417946757816469698944430651728556679608411164768 : Int) * 3) * (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) = (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163 : Int) * 3 * 110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH2)) = N3.frac (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163) (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163 : Int) * 110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 = (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163 : Int) * 110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH2)) = q11EdgeS004G017082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 1 4 q11EdgeS004G017082F01LogH2 q11EdgeS004G017082F01LogH1 q11EdgeS004G017082F01LogH2_exact hBridge32
theorem q11EdgeS004G017082F01LogH0_exact : hsum (q11EdgeS004G017082F01LogY ^ 2) 0 6 = q11EdgeS004G017082F01LogH0 := by
  have hBridge1 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt2 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge6 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge8 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082F01LogH0 = N3.frac (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532) (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082F01LogH1 = N3.frac (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163) (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185) := rfl
  have hInt19 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29053241690899916491369 : Int) * (36958126985511447358717878419553118663562741614649633944386975868244554797227104945075845328701085163 : Int) * (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) = (1073753395753034436338914068652354313807393894082071752435352653217779577945219133966642783248248325187708454544069823458147 : Int) * 4115108986719118759266921 * 110404327488107189853375345126109817448039342252708364579320654155324567558389359649557497160869761185 := rfl
  have hBridge23 : ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH1) = N3.frac (1073753395753034436338914068652354313807393894082071752435352653217779577945219133966642783248248325187708454544069823458147) (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 + (1073753395753034436338914068652354313807393894082071752435352653217779577945219133966642783248248325187708454544069823458147 : Int) * 1) * (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) = (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532 : Int) * 1 * 454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH1)) = N3.frac (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532) (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532 : Int) * 454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 = (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532 : Int) * 454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082F01LogY ^ 2) * q11EdgeS004G017082F01LogH1)) = q11EdgeS004G017082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 0 5 q11EdgeS004G017082F01LogH1 q11EdgeS004G017082F01LogH0 q11EdgeS004G017082F01LogH1_exact hBridge32
theorem q11EdgeS004G017082F01LogP0_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F01LogP0 := by
  have hBridge1 : q11EdgeS004G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082F01LogP1_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F01LogP1 := by
  have hBridge1 : q11EdgeS004G017082F01LogP1 = N3.frac (29053241690899916491369) (4115108986719118759266921) := rfl
  have hBridge2 : q11EdgeS004G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt4 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge8 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge10 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29053241690899916491369 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 1 * 4115108986719118759266921 := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogP0 * (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29053241690899916491369 : Int) * 4115108986719118759266921 = (29053241690899916491369 : Int) * 4115108986719118759266921 := rfl
  have hBridge19 : (q11EdgeS004G017082F01LogP0 * (q11EdgeS004G017082F01LogY ^ 2)) = q11EdgeS004G017082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 0 q11EdgeS004G017082F01LogP0 q11EdgeS004G017082F01LogP1 q11EdgeS004G017082F01LogP0_exact hBridge19
theorem q11EdgeS004G017082F01LogP2_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F01LogP2 := by
  have hBridge1 : q11EdgeS004G017082F01LogP2 = N3.frac (844090852749845038749930561638657891451494161) (16934121972576452333038086549233807877613324820241) := rfl
  have hBridge2 : q11EdgeS004G017082F01LogP1 = N3.frac (29053241690899916491369) (4115108986719118759266921) := rfl
  have hBridge3 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt4 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge8 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge10 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge9.trans hBridge8
  have hInt11 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16934121972576452333038086549233807877613324820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29053241690899916491369 : Int) * (29053241690899916491369 : Int) * (16934121972576452333038086549233807877613324820241 : Int) = (844090852749845038749930561638657891451494161 : Int) * 4115108986719118759266921 * 4115108986719118759266921 := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogP1 * (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (844090852749845038749930561638657891451494161) (16934121972576452333038086549233807877613324820241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16934121972576452333038086549233807877613324820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16934121972576452333038086549233807877613324820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (844090852749845038749930561638657891451494161 : Int) * 16934121972576452333038086549233807877613324820241 = (844090852749845038749930561638657891451494161 : Int) * 16934121972576452333038086549233807877613324820241 := rfl
  have hBridge19 : (q11EdgeS004G017082F01LogP1 * (q11EdgeS004G017082F01LogY ^ 2)) = q11EdgeS004G017082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 1 q11EdgeS004G017082F01LogP1 q11EdgeS004G017082F01LogP2 q11EdgeS004G017082F01LogP1_exact hBridge19
theorem q11EdgeS004G017082F01LogP3_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F01LogP3 := by
  have hBridge1 : q11EdgeS004G017082F01LogP3 = N3.frac (24523575554019060299452455850735659524388289368025924374019710396409) (69685757511547049349879577844396856944370648622712329044722032275262547961) := rfl
  have hBridge2 : q11EdgeS004G017082F01LogP2 = N3.frac (844090852749845038749930561638657891451494161) (16934121972576452333038086549233807877613324820241) := rfl
  have hBridge3 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt4 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge8 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge10 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge9.trans hBridge8
  have hInt11 : (16934121972576452333038086549233807877613324820241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69685757511547049349879577844396856944370648622712329044722032275262547961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (844090852749845038749930561638657891451494161 : Int) * (29053241690899916491369 : Int) * (69685757511547049349879577844396856944370648622712329044722032275262547961 : Int) = (24523575554019060299452455850735659524388289368025924374019710396409 : Int) * 16934121972576452333038086549233807877613324820241 * 4115108986719118759266921 := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogP2 * (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (24523575554019060299452455850735659524388289368025924374019710396409) (69685757511547049349879577844396856944370648622712329044722032275262547961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69685757511547049349879577844396856944370648622712329044722032275262547961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69685757511547049349879577844396856944370648622712329044722032275262547961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24523575554019060299452455850735659524388289368025924374019710396409 : Int) * 69685757511547049349879577844396856944370648622712329044722032275262547961 = (24523575554019060299452455850735659524388289368025924374019710396409 : Int) * 69685757511547049349879577844396856944370648622712329044722032275262547961 := rfl
  have hBridge19 : (q11EdgeS004G017082F01LogP2 * (q11EdgeS004G017082F01LogY ^ 2)) = q11EdgeS004G017082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 2 q11EdgeS004G017082F01LogP2 q11EdgeS004G017082F01LogP3 q11EdgeS004G017082F01LogP2_exact hBridge19
theorem q11EdgeS004G017082F01LogP4_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F01LogP4 := by
  have hBridge1 : q11EdgeS004G017082F01LogP4 = N3.frac (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921) (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081) := rfl
  have hBridge2 : q11EdgeS004G017082F01LogP3 = N3.frac (24523575554019060299452455850735659524388289368025924374019710396409) (69685757511547049349879577844396856944370648622712329044722032275262547961) := rfl
  have hBridge3 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt4 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge8 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge10 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge9.trans hBridge8
  have hInt11 : (69685757511547049349879577844396856944370648622712329044722032275262547961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24523575554019060299452455850735659524388289368025924374019710396409 : Int) * (29053241690899916491369 : Int) * (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 : Int) = (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921 : Int) * 69685757511547049349879577844396856944370648622712329044722032275262547961 * 4115108986719118759266921 := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogP3 * (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921) (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921 : Int) * 286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 = (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921 : Int) * 286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 := rfl
  have hBridge19 : (q11EdgeS004G017082F01LogP3 * (q11EdgeS004G017082F01LogY ^ 2)) = q11EdgeS004G017082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 3 q11EdgeS004G017082F01LogP3 q11EdgeS004G017082F01LogP4 q11EdgeS004G017082F01LogP3_exact hBridge19
theorem q11EdgeS004G017082F01LogP5_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F01LogP5 := by
  have hBridge1 : q11EdgeS004G017082F01LogP5 = N3.frac (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849) (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601) := rfl
  have hBridge2 : q11EdgeS004G017082F01LogP4 = N3.frac (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921) (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081) := rfl
  have hBridge3 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt4 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge8 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge10 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge9.trans hBridge8
  have hInt11 : (286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (712489367695960579815071387566711377004627831111594235678122379207177140529995879417093921 : Int) * (29053241690899916491369 : Int) * (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 : Int) = (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849 : Int) * 286764486982096597021754143184700824540361927929112635270962738065778097554258077011837654963298081 * 4115108986719118759266921 := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogP4 * (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849) (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849 : Int) * 1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 = (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849 : Int) * 1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 := rfl
  have hBridge19 : (q11EdgeS004G017082F01LogP4 * (q11EdgeS004G017082F01LogY ^ 2)) = q11EdgeS004G017082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 4 q11EdgeS004G017082F01LogP4 q11EdgeS004G017082F01LogP5 q11EdgeS004G017082F01LogP4_exact hBridge19
theorem q11EdgeS004G017082F01LogP6_exact : (q11EdgeS004G017082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F01LogP6 := by
  have hBridge1 : q11EdgeS004G017082F01LogP6 = N3.frac (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281) (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521) := rfl
  have hBridge2 : q11EdgeS004G017082F01LogP5 = N3.frac (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849) (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601) := rfl
  have hBridge3 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hInt4 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge8 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge10 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge9.trans hBridge8
  have hInt11 : (1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20700125801867202093994470704120640560553457898601547957016904712171409216390986351657542141147825256308658867849 : Int) * (29053241690899916491369 : Int) * (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 : Int) = (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281 : Int) * 1180067117451923449604621735800248162011386691696121120220048172697688734979777086164347721396394676240409691256259966078601 * 4115108986719118759266921 := rfl
  have hBridge15 : (q11EdgeS004G017082F01LogP5 * (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281) (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281 : Int) * 4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 = (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281 : Int) * 4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 := rfl
  have hBridge19 : (q11EdgeS004G017082F01LogP5 * (q11EdgeS004G017082F01LogY ^ 2)) = q11EdgeS004G017082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01LogY ^ 2) 5 q11EdgeS004G017082F01LogP5 q11EdgeS004G017082F01LogP6 q11EdgeS004G017082F01LogP5_exact hBridge19
def q11EdgeS004G017082F01LogPositive : QI := ⟨((1431642362699 : Rat) / 549755813888), ((2863284725401 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F01LogPositive_exact : logPos q11EdgeS004G017082F01LogArgument q11EdgeS004G017082F01LogK = q11EdgeS004G017082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082F01LogArgument q11EdgeS004G017082F01LogK q11EdgeS004G017082F01LogDown q11EdgeS004G017082F01LogUp q11EdgeS004G017082F01LogY q11EdgeS004G017082F01LogH0 q11EdgeS004G017082F01LogP6 q11EdgeS004G017082F01LogPositive
    q11EdgeS004G017082F01LogDown_exact q11EdgeS004G017082F01LogUp_exact q11EdgeS004G017082F01LogY_exact q11EdgeS004G017082F01LogH0_exact q11EdgeS004G017082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F01LogDown = N3.frac (929061512813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082F01LogUp = N3.frac (464530756407) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082F01LogY = N3.frac (-170450114963) (2028573140589) := rfl
  have hBridge7 : q11EdgeS004G017082F01LogH0 = N3.frac (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532) (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385) := rfl
  have hBridge8 : q11EdgeS004G017082F01LogP6 = N3.frac (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281) (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (929061512813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929061512812 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2028573140589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028573140588 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-170450114963 : Int) * 1 < (0 : Int) * 2028573140589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170450114962 rfl
  have hBridge16 : q11EdgeS004G017082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082F01LogY) = N3.frac (170450114963) (2028573140589) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-170450114963) (2028573140589))
  have hInt18 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-170450114963 : Int) * (455399593614743562534118282351747896688191270197088703037153899141827942545159397307240515520860198677745439588204156763719532 : Int) * (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) = (-77622913085736520965704640836695522994495648969626765100591449369048279848788178090178938502822006689272730767458369899090468256888557316 : Int) * 2028573140589 * 454325840218990528097779368283095542374383876303006631284718546488610162967214178173273872737611950352557731133660086940261385 := rfl
  have hBridge22 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0) = N3.frac (-77622913085736520965704640836695522994495648969626765100591449369048279848788178090178938502822006689272730767458369899090468256888557316) (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77622913085736520965704640836695522994495648969626765100591449369048279848788178090178938502822006689272730767458369899090468256888557316 : Int) * (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) = (-155245826171473041931409281673391045988991297939253530201182898738096559697576356180357877005644013378545461534916739798180936513777114632 : Int) * 1 * 921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) = N3.frac (-155245826171473041931409281673391045988991297939253530201182898738096559697576356180357877005644013378545461534916739798180936513777114632) (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9850963765080393565191343710336262517478895004290622505982870359908564155488767424637610326299748426894810137268141910277193355162366087635262992015978662619869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170450114963 : Int) * (601405757953681260303408695067745802945515198277056343020207828827646679584098733423528790060588682510529673994400778845658599920095281 : Int) * (9850963765080393565191343710336262517478895004290622505982870359908564155488767424637610326299748426894810137268141910277193355162366087635262992015978662619869 : Int) = (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * 2028573140589 * 4856104799958136011805816180422578594928056777818716984415778105041689969147088299123380544275607083270597561605178281366647370396223813981825257521 := rfl
  have hBridge32 : ((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) = N3.frac (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603) (9850963765080393565191343710336262517478895004290622505982870359908564155488767424637610326299748426894810137268141910277193355162366087635262992015978662619869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2028573140589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-170450114963 : Int) * (-170450114963 : Int) * (4115108986719118759266921 : Int) = (29053241690899916491369 : Int) * 2028573140589 * 2028573140589 := rfl
  have hBridge37 : (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) = N3.frac (29053241690899916491369) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082F01LogY ^ 2) = (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogY) := pow_two q11EdgeS004G017082F01LogY
  have hBridge39 : (q11EdgeS004G017082F01LogY ^ 2) = N3.frac (29053241690899916491369) (4115108986719118759266921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4115108986719118759266921 - (29053241690899916491369 : Int) * 1) * (4115108986719118759266921 : Int) = (4086055745028218842775552 : Int) * 1 * 4115108986719118759266921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2)) = N3.frac (4086055745028218842775552) (4115108986719118759266921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9850963765080393565191343710336262517478895004290622505982870359908564155488767424637610326299748426894810137268141910277193355162366087635262992015978662619869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4115108986719118759266921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9781414591029632717243663886095773962734129459884253106527517309226972199364969735724214341535638679235667471531714877224705907775658340044755928988761014140928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4086055745028218842775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * 4115108986719118759266921 * (9781414591029632717243663886095773962734129459884253106527517309226972199364969735724214341535638679235667471531714877224705907775658340044755928988761014140928 : Int) = (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * 9850963765080393565191343710336262517478895004290622505982870359908564155488767424637610326299748426894810137268141910277193355162366087635262992015978662619869 * (4086055745028218842775552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))) = N3.frac (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603) (9781414591029632717243663886095773962734129459884253106527517309226972199364969735724214341535638679235667471531714877224705907775658340044755928988761014140928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9781414591029632717243663886095773962734129459884253106527517309226972199364969735724214341535638679235667471531714877224705907775658340044755928988761014140928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * (4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 : Int) = (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * 1 * 9781414591029632717243663886095773962734129459884253106527517309226972199364969735724214341535638679235667471531714877224705907775658340044755928988761014140928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2)))) = N3.frac (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603) (4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G017082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G017082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((464530756407 : Int) * 1099511627776 - (929061512813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082F01LogUp - q11EdgeS004G017082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (929061512813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (929061512813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (929061512813 : Int) = (1 : Int) * 1099511627776 * (929061512813 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082F01LogUp - q11EdgeS004G017082F01LogDown) / q11EdgeS004G017082F01LogDown) = N3.frac (1) (929061512813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (268988901253314899724200756867633783975188560146816960429506726003741735482536667732415894392230063678980855467122159123679412463830604351230788047190927888875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155245826171473041931409281673391045988991297939253530201182898738096559697576356180357877005644013378545461534916739798180936513777114632 : Int) * 4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 - (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * 921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765) * (268988901253314899724200756867633783975188560146816960429506726003741735482536667732415894392230063678980855467122159123679412463830604351230788047190927888875520 : Int) = (-45310221422834183436485919902044825544128453798934721364158672286098906282159318834248010412654711568315148691059626362804037335932845230749175623632831790647941 : Int) * 921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 * 4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) = N3.frac (-45310221422834183436485919902044825544128453798934721364158672286098906282159318834248010412654711568315148691059626362804037335932845230749175623632831790647941) (268988901253314899724200756867633783975188560146816960429506726003741735482536667732415894392230063678980855467122159123679412463830604351230788047190927888875520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (268988901253314899724200756867633783975188560146816960429506726003741735482536667732415894392230063678980855467122159123679412463830604351230788047190927888875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25652780652362337086124492346537950894850593580896087687445328331350492046598116658441152037833219879053197428428855812423650022872028765795782856673329152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45310221422834183436485919902044825544128453798934721364158672286098906282159318834248010412654711568315148691059626362804037335932845230749175623632831790647941 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 268988901253314899724200756867633783975188560146816960429506726003741735482536667732415894392230063678980855467122159123679412463830604351230788047190927888875520) * (25652780652362337086124492346537950894850593580896087687445328331350492046598116658441152037833219879053197428428855812423650022872028765795782856673329152000000000000000000000 : Int) = (66803490886666952544676713189757806784199452920884085204762514383073850912603075695527889784036309205861387724164943388040817299050751602034168408471649474318124436739096694411 : Int) * 268988901253314899724200756867633783975188560146816960429506726003741735482536667732415894392230063678980855467122159123679412463830604351230788047190927888875520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogK : Rat) * L2.lo)) = N3.frac (66803490886666952544676713189757806784199452920884085204762514383073850912603075695527889784036309205861387724164943388040817299050751602034168408471649474318124436739096694411) (25652780652362337086124492346537950894850593580896087687445328331350492046598116658441152037833219879053197428428855812423650022872028765795782856673329152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155245826171473041931409281673391045988991297939253530201182898738096559697576356180357877005644013378545461534916739798180936513777114632 : Int) * 4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 + (102509680582615122447774740335071083185323809571587993193022787055825002047854854138783172834967632669376490390368524172539246789829863260363789603 : Int) * 921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765) * (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 : Int) = (-15103407140940969123873944079525190107563865326594778581701932535615891258527726028007582126233148473101100750488664982953698932757955304534098112891397257930537 : Int) * 921633196543773823102555941194847581233150229975873856608534641693335116408104768457166795043356181270665582434741105894804821398012855765 * 4890707295514816358621831943047886981367064729942126553263758654613486099682484867862107170767819339617833735765857438612352953887829170022377964494380507070464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) = N3.frac (-15103407140940969123873944079525190107563865326594778581701932535615891258527726028007582126233148473101100750488664982953698932757955304534098112891397257930537) (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (929061512813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15103407140940969123873944079525190107563865326594778581701932535615891258527726028007582126233148473101100750488664982953698932757955304534098112891397257930537 : Int) * 929061512813 + (1 : Int) * 89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840) * (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 : Int) = (-15103407140844459941384016184908288206850603745792314067536873315302777664365599950783569010015483040439076224454087760231626427364094805658179820413878262146857 : Int) * 89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 * 929061512813 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogUp - q11EdgeS004G017082F01LogDown) / q11EdgeS004G017082F01LogDown)) = N3.frac (-15103407140844459941384016184908288206850603745792314067536873315302777664365599950783569010015483040439076224454087760231626427364094805658179820413878262146857) (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8550926884120779028708164115512650298283531193632029229148442777116830682199372219480384012611073293017732476142951937474550007624009588598594285557776384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15103407140844459941384016184908288206850603745792314067536873315302777664365599950783569010015483040439076224454087760231626427364094805658179820413878262146857 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840) * (8550926884120779028708164115512650298283531193632029229148442777116830682199372219480384012611073293017732476142951937474550007624009588598594285557776384000000000000000000000 : Int) = (22267830295565213137571942617065685290907564196545849468680680255833889772927518618617083101475873906974178585618530277169798592802793457311476247884820385406440405717535472423 : Int) * 89662967084438299908066918955877927991729520048938986809835575334580578494178889244138631464076687892993618489040719707893137487943534783743596015730309296291840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogUp - q11EdgeS004G017082F01LogDown) / q11EdgeS004G017082F01LogDown)) + ((q11EdgeS004G017082F01LogK : Rat) * L2.hi)) = N3.frac (22267830295565213137571942617065685290907564196545849468680680255833889772927518618617083101475873906974178585618530277169798592802793457311476247884820385406440405717535472423) (8550926884120779028708164115512650298283531193632029229148442777116830682199372219480384012611073293017732476142951937474550007624009588598594285557776384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25652780652362337086124492346537950894850593580896087687445328331350492046598116658441152037833219879053197428428855812423650022872028765795782856673329152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2863284725398 : Int) * 25652780652362337086124492346537950894850593580896087687445328331350492046598116658441152037833219879053197428428855812423650022872028765795782856673329152000000000000000000000 ≤ (66803490886666952544676713189757806784199452920884085204762514383073850912603075695527889784036309205861387724164943388040817299050751602034168408471649474318124436739096694411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23940883941359738453025924550946224576582335581684673471299065201079394945370088662024346106919125730064821444860487428718369622093287852849329080427504602327343891699451559936 rfl
  have hInt115 : (66803490886666952544676713189757806784199452920884085204762514383073850912603075695527889784036309205861387724164943388040817299050751602034168408471649474318124436739096694411 : Int) * 1099511627776 < ((2863284725398 : Int)+1) * 25652780652362337086124492346537950894850593580896087687445328331350492046598116658441152037833219879053197428428855812423650022872028765795782856673329152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1711896711002598633098567795591726318268257999211414216146263130271097101228027996416805930914094148988375983568368383705280400778740912946453776245824549672656108300548440063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogK : Rat) * L2.lo))) = N3.frac (2863284725398) 1099511627776 := root129_rdn_cert (2863284725398 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8550926884120779028708164115512650298283531193632029229148442777116830682199372219480384012611073293017732476142951937474550007624009588598594285557776384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2863284725401 : Int)-1) * 8550926884120779028708164115512650298283531193632029229148442777116830682199372219480384012611073293017732476142951937474550007624009588598594285557776384000000000000000000000 < (22267830295565213137571942617065685290907564196545849468680680255833889772927518618617083101475873906974178585618530277169798592802793457311476247884820385406440405717535472423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1392289203372444972584281371727296994325505898686826340326320897770859712936110709153576651752025190317419402490813050393431070971008208092799423578012244425284550833888821247 rfl
  have hInt119 : (22267830295565213137571942617065685290907564196545849468680680255833889772927518618617083101475873906974178585618530277169798592802793457311476247884820385406440405717535472423 : Int) * 1099511627776 ≤ (2863284725401 : Int) * 8550926884120779028708164115512650298283531193632029229148442777116830682199372219480384012611073293017732476142951937474550007624009588598594285557776384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7158637680748334056123882743785353303958025294945202888822121879345970969263261510326807360859048102700313073652138887081118936653001380505794861979764139574715449166111178752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogUp - q11EdgeS004G017082F01LogDown) / q11EdgeS004G017082F01LogDown)) + ((q11EdgeS004G017082F01LogK : Rat) * L2.hi))) = N3.frac (2863284725401) 1099511627776 := root129_rup_cert (2863284725401 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082F01LogPositive.lo = N3.frac (1431642362699) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G017082F01LogPositive.hi = N3.frac (2863284725401) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2863284725398 : Int) * 549755813888 = (1431642362699 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogK : Rat) * L2.lo))) = q11EdgeS004G017082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2863284725401 : Int) * 1099511627776 = (2863284725401 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082F01LogY * q11EdgeS004G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082F01LogY) * q11EdgeS004G017082F01LogP6) / ((1 : Rat) - (q11EdgeS004G017082F01LogY ^ 2))))) + ((q11EdgeS004G017082F01LogUp - q11EdgeS004G017082F01LogDown) / q11EdgeS004G017082F01LogDown)) + ((q11EdgeS004G017082F01LogK : Rat) * L2.hi))) = q11EdgeS004G017082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082F01LogValue : QI := ⟨((1431642362699 : Rat) / 549755813888), ((2863284725401 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082F01LogValue_exact : logI q11EdgeS004G017082F01LogArgument = q11EdgeS004G017082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082F01LogArgument q11EdgeS004G017082F01LogK q11EdgeS004G017082F01LogPositive q11EdgeS004G017082F01LogValue q11EdgeS004G017082F01LogK_exact q11EdgeS004G017082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F01LogArgument = N3.frac (1702574522935781248713869185619836994643721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (1702574522935781248713869185619836994643721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1702574522935781248713869185619836994643720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F01LogPositive.lo = N3.frac (1431642362699) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G017082F01LogPositive.hi = N3.frac (2863284725401) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082F01LogValue.lo = N3.frac (1431642362699) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G017082F01LogValue.hi = N3.frac (2863284725401) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1431642362699 : Int) * 549755813888 = (1431642362699 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G017082F01LogPositive.lo = q11EdgeS004G017082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2863284725401 : Int) * 1099511627776 = (2863284725401 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082F01LogPositive.hi = q11EdgeS004G017082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082F01AtanMagnitude : Rat := ((1277942642837890120061 : Rat) / 263509249462500000000)
def q11EdgeS004G017082F01AtanReduced : Rat := ((263509249462500000000 : Rat) / 1277942642837890120061)
def q11EdgeS004G017082F01AtanRatio : Rat := ((-223905644987890120061 : Rat) / 5375279820814060480244)
def q11EdgeS004G017082F01AtanDown : Rat := ((-45799822223 : Rat) / 1099511627776)
def q11EdgeS004G017082F01AtanUp : Rat := ((-22899911111 : Rat) / 549755813888)
def q11EdgeS004G017082F01AtanIndex : Nat := 1
theorem q11EdgeS004G017082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082F01AtanArgument = q11EdgeS004G017082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082F01AtanArgument = N3.frac (1277942642837890120061) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (1277942642837890120061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277942642837890120061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082F01AtanMagnitude = N3.frac (1277942642837890120061) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1277942642837890120061 : Int) * 263509249462500000000 = (1277942642837890120061 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082F01AtanArgument = q11EdgeS004G017082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082F01AtanMagnitude = q11EdgeS004G017082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G017082F01AtanMagnitude = N3.frac (1277942642837890120061) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (1277942642837890120061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014433393375390120060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (1277942642837890120061 : Int) = (263509249462500000000 : Int) * 1 * (1277942642837890120061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082F01AtanMagnitude) = N3.frac (263509249462500000000) (1277942642837890120061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082F01AtanReduced = N3.frac (263509249462500000000) (1277942642837890120061) := rfl
  have hInt14 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 1277942642837890120061 = (263509249462500000000 : Int) * 1277942642837890120061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082F01AtanMagnitude) = q11EdgeS004G017082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082F01AtanIndex_exact : atIdx q11EdgeS004G017082F01AtanReduced = q11EdgeS004G017082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G017082F01AtanReduced = N3.frac (263509249462500000000) (1277942642837890120061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1277942642837890120061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277942642837890120060 rfl
  have hInt12 : (1 : Int) * 1277942642837890120061 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 830131352862109879939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1277942642837890120061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277942642837890120060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263509249462500000000 : Int) * 8 < (3 : Int) * 1277942642837890120061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1725753932813670360182 rfl
  have hBridge25 : q11EdgeS004G017082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G017082F01AtanIndex]
theorem q11EdgeS004G017082F01AtanRatio_exact : (q11EdgeS004G017082F01AtanReduced - (q11EdgeS004G017082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082F01AtanReduced * ((q11EdgeS004G017082F01AtanIndex : Rat) / 4)) = q11EdgeS004G017082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G017082F01AtanReduced = N3.frac (263509249462500000000) (1277942642837890120061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G017082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G017082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5111770571351560480244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 4 - (1 : Int) * 1277942642837890120061) * (5111770571351560480244 : Int) = (-223905644987890120061 : Int) * 1277942642837890120061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082F01AtanReduced - ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-223905644987890120061) (5111770571351560480244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (1 : Int) * (1277942642837890120061 : Int) = (65877312365625000000 : Int) * 1277942642837890120061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082F01AtanReduced * ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (65877312365625000000) (1277942642837890120061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1277942642837890120061 + (65877312365625000000 : Int) * 1) * (1277942642837890120061 : Int) = (1343819955203515120061 : Int) * 1 * 1277942642837890120061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082F01AtanReduced * ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1343819955203515120061) (1277942642837890120061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5111770571351560480244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1277942642837890120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5375279820814060480244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1343819955203515120061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-223905644987890120061 : Int) * 1277942642837890120061 * (5375279820814060480244 : Int) = (-223905644987890120061 : Int) * 5111770571351560480244 * (1343819955203515120061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082F01AtanReduced - ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F01AtanReduced * ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-223905644987890120061) (5375279820814060480244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082F01AtanRatio = N3.frac (-223905644987890120061) (5375279820814060480244) := rfl
  have hInt35 : (5375279820814060480244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5375279820814060480244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-223905644987890120061 : Int) * 5375279820814060480244 = (-223905644987890120061 : Int) * 5375279820814060480244 := rfl
  have hBridge38 : ((q11EdgeS004G017082F01AtanReduced - ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082F01AtanReduced * ((q11EdgeS004G017082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082F01AtanDown_exact : rdn q11EdgeS004G017082F01AtanRatio = q11EdgeS004G017082F01AtanDown := by
  have hBridge1 : q11EdgeS004G017082F01AtanRatio = N3.frac (-223905644987890120061) (5375279820814060480244) := rfl
  have hInt2 : 0 < (5375279820814060480244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45799822223 : Int) * 5375279820814060480244 ≤ (-223905644987890120061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3293023417847021248076 rfl
  have hInt4 : (-223905644987890120061 : Int) * 1099511627776 < ((-45799822223 : Int)+1) * 5375279820814060480244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2082256402967039232167 rfl
  have hBridge5 : (rdn q11EdgeS004G017082F01AtanRatio) = N3.frac (-45799822223) 1099511627776 := root129_rdn_cert (-45799822223 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45799822223 : Int) * 1099511627776 = (-45799822223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082F01AtanRatio) = q11EdgeS004G017082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082F01AtanUp_exact : rup q11EdgeS004G017082F01AtanRatio = q11EdgeS004G017082F01AtanUp := by
  have hBridge1 : q11EdgeS004G017082F01AtanRatio = N3.frac (-223905644987890120061) (5375279820814060480244) := rfl
  have hInt2 : 0 < (5375279820814060480244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45799822222 : Int)-1) * 5375279820814060480244 < (-223905644987890120061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293023417847021248075 rfl
  have hInt4 : (-223905644987890120061 : Int) * 1099511627776 ≤ (-45799822222 : Int) * 5375279820814060480244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2082256402967039232168 rfl
  have hBridge5 : (rup q11EdgeS004G017082F01AtanRatio) = N3.frac (-45799822222) 1099511627776 := root129_rup_cert (-45799822222 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082F01AtanUp = N3.frac (-22899911111) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45799822222 : Int) * 549755813888 = (-22899911111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082F01AtanRatio) = q11EdgeS004G017082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082F01AtanH0 : Rat := ((8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G017082F01AtanH1 : Rat := ((2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G017082F01AtanH2 : Rat := ((1222909549071194291392932225413075488173330437975075333322100148761517213413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G017082F01AtanH3 : Rat := ((144493677194183748539271566897850582866686080079999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G017082F01AtanH4 : Rat := ((13279305402319995279812375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082F01AtanP1 : Rat := ((2097623715658404661729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082F01AtanP2 : Rat := ((4400025252492571690452103305056478917269441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082F01AtanP3 : Rat := ((9229597319124278377196400442253748366904176383157921477953923489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082F01AtanP4 : Rat := ((19360222222572319257061790547757175722639226705748813112774441571300938360823392452481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082F01AtanP5 : Rat := ((40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082F01AtanP6 : Rat := ((85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082F01AtanH6_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 6 0 = q11EdgeS004G017082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082F01AtanH5_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 5 1 = q11EdgeS004G017082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2097623715658404661729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH6)) = q11EdgeS004G017082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F01AtanDown ^ 2) 5 0 q11EdgeS004G017082F01AtanH6 q11EdgeS004G017082F01AtanH5 q11EdgeS004G017082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f12d0ede65fad941 : q11EdgeS004G017082F01AtanH4 = N3.frac (13279305402319995279812375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanH4_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 4 2 = q11EdgeS004G017082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH4 = N3.frac (13279305402319995279812375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f12d0ede65fad941
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2097623715658404661729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2097623715658404661729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH5) = N3.frac (-2097623715658404661729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2097623715658404661729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279305402319995279812375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH5)) = N3.frac (13279305402319995279812375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279305402319995279812375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279305402319995279812375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH5)) = q11EdgeS004G017082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F01AtanDown ^ 2) 4 1 q11EdgeS004G017082F01AtanH5 q11EdgeS004G017082F01AtanH4 q11EdgeS004G017082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_296e2194997fb7a0 : q11EdgeS004G017082F01AtanH3 = N3.frac (144493677194183748539271566897850582866686080079999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanH3_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 3 3 = q11EdgeS004G017082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH3 = N3.frac (144493677194183748539271566897850582866686080079999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_296e2194997fb7a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F01AtanH4 = N3.frac (13279305402319995279812375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f12d0ede65fad941
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2097623715658404661729 : Int) * (13279305402319995279812375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27854985939377194699033077294490868464463096375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH4) = N3.frac (-27854985939377194699033077294490868464463096375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27854985939377194699033077294490868464463096375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144493677194183748539271566897850582866686080079999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH4)) = N3.frac (144493677194183748539271566897850582866686080079999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144493677194183748539271566897850582866686080079999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144493677194183748539271566897850582866686080079999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH4)) = q11EdgeS004G017082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F01AtanDown ^ 2) 3 2 q11EdgeS004G017082F01AtanH4 q11EdgeS004G017082F01AtanH3 q11EdgeS004G017082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db7f3fd2bbb148b4 : q11EdgeS004G017082F01AtanH2 = N3.frac (1222909549071194291392932225413075488173330437975075333322100148761517213413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanH2_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 2 4 = q11EdgeS004G017082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH2 = N3.frac (1222909549071194291392932225413075488173330437975075333322100148761517213413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db7f3fd2bbb148b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F01AtanH3 = N3.frac (144493677194183748539271566897850582866686080079999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_296e2194997fb7a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2097623715658404661729 : Int) * (144493677194183748539271566897850582866686080079999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-303093364045209801658588520353408659023180511945720931234589746853658271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH3) = N3.frac (-303093364045209801658588520353408659023180511945720931234589746853658271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-303093364045209801658588520353408659023180511945720931234589746853658271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222909549071194291392932225413075488173330437975075333322100148761517213413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH3)) = N3.frac (1222909549071194291392932225413075488173330437975075333322100148761517213413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222909549071194291392932225413075488173330437975075333322100148761517213413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222909549071194291392932225413075488173330437975075333322100148761517213413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH3)) = q11EdgeS004G017082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F01AtanDown ^ 2) 2 3 q11EdgeS004G017082F01AtanH3 q11EdgeS004G017082F01AtanH2 q11EdgeS004G017082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6291f82fc897b0e9 : q11EdgeS004G017082F01AtanH1 = N3.frac (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanH1_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 1 5 = q11EdgeS004G017082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH1 = N3.frac (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6291f82fc897b0e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F01AtanH2 = N3.frac (1222909549071194291392932225413075488173330437975075333322100148761517213413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db7f3fd2bbb148b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2097623715658404661729 : Int) * (1222909549071194291392932225413075488173330437975075333322100148761517213413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2565204072236862716979818622976792213172099101312157765222285896216415656481012208484996966571077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH2) = N3.frac (-2565204072236862716979818622976792213172099101312157765222285896216415656481012208484996966571077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2565204072236862716979818622976792213172099101312157765222285896216415656481012208484996966571077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH2)) = N3.frac (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH2)) = q11EdgeS004G017082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F01AtanDown ^ 2) 1 4 q11EdgeS004G017082F01AtanH2 q11EdgeS004G017082F01AtanH1 q11EdgeS004G017082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8fe73c6956fedd91 : q11EdgeS004G017082F01AtanH0 = N3.frac (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanH0_exact : hsum (-q11EdgeS004G017082F01AtanDown ^ 2) 0 6 = q11EdgeS004G017082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge8 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (-2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082F01AtanH0 = N3.frac (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fe73c6956fedd91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082F01AtanH1 = N3.frac (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6291f82fc897b0e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2097623715658404661729 : Int) * (2464499822416414282449270252002855900152951624220621791523610771138447367620158823068036213445174203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5169593274736597376039557382058352825761346377895080575451591549883593655887438534638222997464764405584716107813692176987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH1) = N3.frac (-5169593274736597376039557382058352825761346377895080575451591549883593655887438534638222997464764405584716107813692176987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5169593274736597376039557382058352825761346377895080575451591549883593655887438534638222997464764405584716107813692176987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH1)) = N3.frac (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082F01AtanDown ^ 2)) * q11EdgeS004G017082F01AtanH1)) = q11EdgeS004G017082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082F01AtanDown ^ 2) 0 5 q11EdgeS004G017082F01AtanH1 q11EdgeS004G017082F01AtanH0 q11EdgeS004G017082F01AtanH1_exact hBridge33
theorem q11EdgeS004G017082F01AtanP0_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d253116fb82a0c8 : q11EdgeS004G017082F01AtanP1 = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanP1_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP1 = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d253116fb82a0c8
  have hBridge2 : q11EdgeS004G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge10 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2097623715658404661729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01AtanP0 * (q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2097623715658404661729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2097623715658404661729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F01AtanP0 * (q11EdgeS004G017082F01AtanDown ^ 2)) = q11EdgeS004G017082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01AtanDown ^ 2) 0 q11EdgeS004G017082F01AtanP0 q11EdgeS004G017082F01AtanP1 q11EdgeS004G017082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e47c299a53a1c6c8 : q11EdgeS004G017082F01AtanP2 = N3.frac (4400025252492571690452103305056478917269441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanP2_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP2 = N3.frac (4400025252492571690452103305056478917269441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e47c299a53a1c6c8
  have hBridge2 : q11EdgeS004G017082F01AtanP1 = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d253116fb82a0c8
  have hBridge3 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge10 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2097623715658404661729 : Int) * (2097623715658404661729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4400025252492571690452103305056478917269441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01AtanP1 * (q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (4400025252492571690452103305056478917269441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4400025252492571690452103305056478917269441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4400025252492571690452103305056478917269441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F01AtanP1 * (q11EdgeS004G017082F01AtanDown ^ 2)) = q11EdgeS004G017082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01AtanDown ^ 2) 1 q11EdgeS004G017082F01AtanP1 q11EdgeS004G017082F01AtanP2 q11EdgeS004G017082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_184a22265e0d97ca : q11EdgeS004G017082F01AtanP3 = N3.frac (9229597319124278377196400442253748366904176383157921477953923489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanP3_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP3 = N3.frac (9229597319124278377196400442253748366904176383157921477953923489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_184a22265e0d97ca
  have hBridge2 : q11EdgeS004G017082F01AtanP2 = N3.frac (4400025252492571690452103305056478917269441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e47c299a53a1c6c8
  have hBridge3 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge10 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4400025252492571690452103305056478917269441 : Int) * (2097623715658404661729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9229597319124278377196400442253748366904176383157921477953923489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01AtanP2 * (q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (9229597319124278377196400442253748366904176383157921477953923489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9229597319124278377196400442253748366904176383157921477953923489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9229597319124278377196400442253748366904176383157921477953923489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F01AtanP2 * (q11EdgeS004G017082F01AtanDown ^ 2)) = q11EdgeS004G017082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01AtanDown ^ 2) 2 q11EdgeS004G017082F01AtanP2 q11EdgeS004G017082F01AtanP3 q11EdgeS004G017082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_501ba2e44e8caa3a : q11EdgeS004G017082F01AtanP4 = N3.frac (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanP4_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP4 = N3.frac (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_501ba2e44e8caa3a
  have hBridge2 : q11EdgeS004G017082F01AtanP3 = N3.frac (9229597319124278377196400442253748366904176383157921477953923489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_184a22265e0d97ca
  have hBridge3 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge10 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9229597319124278377196400442253748366904176383157921477953923489 : Int) * (2097623715658404661729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01AtanP3 * (q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F01AtanP3 * (q11EdgeS004G017082F01AtanDown ^ 2)) = q11EdgeS004G017082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01AtanDown ^ 2) 3 q11EdgeS004G017082F01AtanP3 q11EdgeS004G017082F01AtanP4 q11EdgeS004G017082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f53bb252e952cdb : q11EdgeS004G017082F01AtanP5 = N3.frac (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanP5_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP5 = N3.frac (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f53bb252e952cdb
  have hBridge2 : q11EdgeS004G017082F01AtanP4 = N3.frac (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_501ba2e44e8caa3a
  have hBridge3 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge10 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19360222222572319257061790547757175722639226705748813112774441571300938360823392452481 : Int) * (2097623715658404661729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01AtanP4 * (q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F01AtanP4 * (q11EdgeS004G017082F01AtanDown ^ 2)) = q11EdgeS004G017082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01AtanDown ^ 2) 4 q11EdgeS004G017082F01AtanP4 q11EdgeS004G017082F01AtanP5 q11EdgeS004G017082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_157b0738765eddf9 : q11EdgeS004G017082F01AtanP6 = N3.frac (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanP6_exact : (q11EdgeS004G017082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G017082F01AtanP6 = N3.frac (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_157b0738765eddf9
  have hBridge2 : q11EdgeS004G017082F01AtanP5 = N3.frac (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f53bb252e952cdb
  have hBridge3 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45799822223 : Int) * (-45799822223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2097623715658404661729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082F01AtanDown ^ 2) = (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanDown) := pow_two q11EdgeS004G017082F01AtanDown
  have hBridge10 : (q11EdgeS004G017082F01AtanDown ^ 2) = N3.frac (2097623715658404661729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40610461274484565739614989482023052657277417228536728404763328403002207438845644490994361640500964511799649 : Int) * (2097623715658404661729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082F01AtanP5 * (q11EdgeS004G017082F01AtanDown ^ 2)) = N3.frac (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082F01AtanP5 * (q11EdgeS004G017082F01AtanDown ^ 2)) = q11EdgeS004G017082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082F01AtanDown ^ 2) 5 q11EdgeS004G017082F01AtanP5 q11EdgeS004G017082F01AtanP6 q11EdgeS004G017082F01AtanP5_exact hBridge19
def q11EdgeS004G017082F01AtanSeries : QI := ⟨((-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167 : Rat) / (45045 * 2 ^ 520)), ((-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G017082F01AtanShifted : QI := ⟨((2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G017082F01AtanPositive : QI := ⟨((20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G017082F01AtanValue : QI := ⟨((1503525297979 : Rat) / 1099511627776), ((1503525297981 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1915f64d3d423e8a : q11EdgeS004G017082F01AtanSeries.lo = N3.frac (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6962a04e268ffc22 : q11EdgeS004G017082F01AtanSeries.hi = N3.frac (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanSeries_exact : atser q11EdgeS004G017082F01AtanRatio = q11EdgeS004G017082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082F01AtanRatio q11EdgeS004G017082F01AtanDown q11EdgeS004G017082F01AtanUp q11EdgeS004G017082F01AtanH0 q11EdgeS004G017082F01AtanP6 q11EdgeS004G017082F01AtanSeries
    q11EdgeS004G017082F01AtanDown_exact q11EdgeS004G017082F01AtanUp_exact q11EdgeS004G017082F01AtanH0_exact q11EdgeS004G017082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F01AtanDown = N3.frac (-45799822223) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082F01AtanUp = N3.frac (-22899911111) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082F01AtanH0 = N3.frac (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fe73c6956fedd91
  have hBridge7 : q11EdgeS004G017082F01AtanP6 = N3.frac (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_157b0738765eddf9
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45799822223 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45799822222 rfl
  have hBridge11 : q11EdgeS004G017082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-45799822223 : Int) * (8942326234296401665781720373608377791726669225775364391382783078863460416632467300857082926118212821519819774777756372370853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-409556951790844241781403855434360843884502770748436738458376058154919075972364514709115053546582790708086974355821141189390456426866219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanH0) = N3.frac (-409556951790844241781403855434360843884502770748436738458376058154919075972364514709115053546582790708086974355821141189390456426866219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082F01AtanDown) = N3.frac (45799822223) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45799822223) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45799822223 : Int) * (85185466673186066514978581631589791275208158623922908710811197971461052550554842285582330923739262703084672116565716528865933121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) = N3.frac (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) / (13 : Rat)) = N3.frac (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-409556951790844241781403855434360843884502770748436738458376058154919075972364514709115053546582790708086974355821141189390456426866219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanH0) - (((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) / (13 : Rat))) = N3.frac (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-409556951790844241781403855434360843884502770748436738458376058154919075972364514709115053546582790708086974355821141189390456426866219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3901479229615213087386672205379505721266210132294853533812210985210574434383872496691473752337213602206372416654954950318672384742807547983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6436611657094002045109592435088889268988424758541284531747309466110044790617979446581162766875942061998916490278909057977770212644505035419836897018405052129977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanH0) + (((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) / (13 : Rat))) = N3.frac (-6436611657094002045109592435088889268988424758541284531747309466110044790617979446581162766875942061998916490278909057977770212644505035419836897018405052129977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22899911111 : Int) * 1099511627776 - (-45799822223 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G017082F01AtanUp - q11EdgeS004G017082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6436611657094002045109592435088889268988424758541284531747309466110044790617979446581162766875942061998916490278909057977770212644505035419836897018405052129977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanH0) + (((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F01AtanUp - q11EdgeS004G017082F01AtanDown)) = N3.frac (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082F01AtanSeries.lo = N3.frac (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1915f64d3d423e8a
  have hBridge53 : q11EdgeS004G017082F01AtanSeries.hi = N3.frac (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6962a04e268ffc22
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanH0) - (((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) / (13 : Rat))) = q11EdgeS004G017082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082F01AtanDown * q11EdgeS004G017082F01AtanH0) + (((-q11EdgeS004G017082F01AtanDown) * q11EdgeS004G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G017082F01AtanUp - q11EdgeS004G017082F01AtanDown)) = q11EdgeS004G017082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cc48658d5d814a62 : q11EdgeS004G017082F01AtanShifted.lo = N3.frac (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8812f4dc40a1611a : q11EdgeS004G017082F01AtanShifted.hi = N3.frac (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanShifted_exact : atanS q11EdgeS004G017082F01AtanReduced = q11EdgeS004G017082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082F01AtanReduced q11EdgeS004G017082F01AtanRatio q11EdgeS004G017082F01AtanIndex q11EdgeS004G017082F01AtanSeries q11EdgeS004G017082F01AtanShifted
    q11EdgeS004G017082F01AtanIndex_exact q11EdgeS004G017082F01AtanRatio_exact q11EdgeS004G017082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082F01AtanSeries.lo = N3.frac (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1915f64d3d423e8a
  have hBridge9 : q11EdgeS004G017082F01AtanSeries.hi = N3.frac (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6962a04e268ffc22
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6436611657094002072146843496322315964578063141821259180122145682913379779936601574090443597156178464070829593975799321267931060063342841128236523286061359652167 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G017082F01AtanSeries.lo) = N3.frac (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6436611656953382881660608565026305221772391582298838928410965840619594065371654576606026424517622873586421494438014653865406451316179581355363356206783211152057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G017082F01AtanSeries.hi) = N3.frac (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082F01AtanShifted.lo = N3.frac (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc48658d5d814a62
  have hBridge21 : q11EdgeS004G017082F01AtanShifted.hi = N3.frac (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8812f4dc40a1611a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G017082F01AtanSeries.lo) = q11EdgeS004G017082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G017082F01AtanSeries.hi) = q11EdgeS004G017082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a53b60c450dff4e2 : q11EdgeS004G017082F01AtanPositive.lo = N3.frac (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8cd595ad60b41c7 : q11EdgeS004G017082F01AtanPositive.hi = N3.frac (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082F01AtanPositive_exact : atanP q11EdgeS004G017082F01AtanMagnitude = q11EdgeS004G017082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082F01AtanMagnitude q11EdgeS004G017082F01AtanReduced q11EdgeS004G017082F01AtanShifted q11EdgeS004G017082F01AtanPositive
    q11EdgeS004G017082F01AtanReduced_exact q11EdgeS004G017082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F01AtanMagnitude = N3.frac (1277942642837890120061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (1277942642837890120061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014433393375390120060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082F01AtanShifted.lo = N3.frac (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc48658d5d814a62
  have hBridge24 : q11EdgeS004G017082F01AtanShifted.hi = N3.frac (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8812f4dc40a1611a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2998364324220748220288105164191225910217004021782042644882605670464892165609965356677172465082018760772625672678361833906441620913790094970231065448585702183547986870623941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F01AtanShifted.hi) = N3.frac (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2998364324207337729222559153039283270158769684832022654993166892981072117589495633547572897159931758270921571254013013426907765371245490189733006459182417660475992365278284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F01AtanShifted.lo) = N3.frac (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082F01AtanPositive.lo = N3.frac (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a53b60c450dff4e2
  have hBridge46 : q11EdgeS004G017082F01AtanPositive.hi = N3.frac (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8cd595ad60b41c7
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082F01AtanShifted.hi) = q11EdgeS004G017082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082F01AtanShifted.lo) = q11EdgeS004G017082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082F01AtanValue_exact : atanI q11EdgeS004G017082F01AtanArgument = q11EdgeS004G017082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082F01AtanArgument q11EdgeS004G017082F01AtanMagnitude q11EdgeS004G017082F01AtanPositive q11EdgeS004G017082F01AtanValue
    q11EdgeS004G017082F01AtanMagnitude_exact q11EdgeS004G017082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F01AtanArgument = N3.frac (1277942642837890120061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (1277942642837890120061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277942642837890120061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082F01AtanPositive.lo = N3.frac (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a53b60c450dff4e2
  have hBridge10 : q11EdgeS004G017082F01AtanPositive.hi = N3.frac (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8cd595ad60b41c7
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1503525297979 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9417138315340749853216454962574055450773360608915434200047925035493217741776681142075697684927679510979168753777967838842025562183710920681577727933629660872957197164899991552 rfl
  have hInt13 : (20163008654239748709684863463674172546712428792149883913005176656207724988574736295931433482617868590714051153319491260503787594545942000436872706530029241959936932861522070377 : Int) * 1099511627776 < ((1503525297979 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5327849677927421200257958026785864930386503487485551144179560932095816944128175390395992445954355764907000314874626501018993569927229832327140624592714531127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G017082F01AtanPositive.lo) = N3.frac (1503525297979) 1099511627776 := root129_rdn_cert (1503525297979 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1503525297981 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9417141263888006981717655433706517153472059884704544035714811464762748809541972071223030065195380088294076875530522868060243941694748724908030568087597402013317128443444330495 rfl
  have hInt17 : (20163008654253159200824134414792456042038035194046703504800414754173549963316343448898978223969479875878113705398250257362752295431749576916675861179987230248052519129499448471 : Int) * 1099511627776 ≤ (1503525297981 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5327846729380164071756757555653403227687804211696441308512674502826285876362884461248660065686655187592092193122071471800775190416192028100687784438746789986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G017082F01AtanPositive.hi) = N3.frac (1503525297981) 1099511627776 := root129_rup_cert (1503525297981 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082F01AtanValue.lo = N3.frac (1503525297979) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082F01AtanValue.hi = N3.frac (1503525297981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1503525297979 : Int) * 1099511627776 = (1503525297979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082F01AtanPositive.lo) = q11EdgeS004G017082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1503525297981 : Int) * 1099511627776 = (1503525297981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082F01AtanPositive.hi) = q11EdgeS004G017082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082F01 : EV := ⟨⟨((2312492129481 : Rat) / 1099511627776), ((2312492129489 : Rat) / 1099511627776)⟩, ⟨((1431642362699 : Rat) / 1099511627776), ((2863284725401 : Rat) / 2199023255552)⟩, ⟨((1503525297979 : Rat) / 1099511627776), ((1503525297981 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082F01AtU_exact : edge q11EdgeS004G017082F01U q11EdgeS004G017082Y = q11EdgeS004G017082F01 := by
  refine q11Edge082_exact q11EdgeS004G017082F01U q11EdgeS004G017082Y q11EdgeS004G017082F01LogArgument q11EdgeS004G017082F01AtanArgument q11EdgeS004G017082F01LogValue q11EdgeS004G017082F01AtanValue q11EdgeS004G017082F01
    q11EdgeS004G017082F01LogArgument_exact q11EdgeS004G017082F01AtanArgument_exact q11EdgeS004G017082F01LogValue_exact q11EdgeS004G017082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082F01U = N3.frac (1277942642837890120061) (354871197835153445000) := rfl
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
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (1277942642837890120061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277942642837890120061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082F01LogValue.lo = N3.frac (1431642362699) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G017082F01LogValue.hi = N3.frac (2863284725401) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1431642362699 : Int) * (1099511627776 : Int) = (1431642362699 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) = N3.frac (1431642362699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2863284725401 : Int) * (2199023255552 : Int) = (2863284725401 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) = N3.frac (2863284725401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082F01AtanValue.lo = N3.frac (1503525297979) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082F01AtanValue.hi = N3.frac (1503525297981) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1431642362699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (332130734923 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) - (1 : Rat)) = N3.frac (332130734923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1277942642837890120061 : Int) * (332130734923 : Int) * (390185008382548491626684088320000 : Int) = (424444029155189347926580635590303 : Int) * 354871197835153445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) - (1 : Rat))) = N3.frac (424444029155189347926580635590303) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1503525297979 : Int) * (2438656302390928072666775552 : Int) = (2476205142614549738039296875 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.lo) = N3.frac (2476205142614549738039296875) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((424444029155189347926580635590303 : Int) * 2438656302390928072666775552 + (2476205142614549738039296875 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (820636851973517306012868135590303 : Int) * 390185008382548491626684088320000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.lo)) = N3.frac (820636851973517306012868135590303) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2863284725401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (664261469849 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) - (1 : Rat)) = N3.frac (664261469849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1277942642837890120061 : Int) * (664261469849 : Int) * (780370016765096983253368176640000 : Int) = (848888058314212523781674941540789 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) - (1 : Rat))) = N3.frac (848888058314212523781674941540789) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1503525297981 : Int) * (2438656302390928072666775552 : Int) = (2476205142617843603657578125 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.hi) = N3.frac (2476205142617843603657578125) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((848888058314212523781674941540789 : Int) * 2438656302390928072666775552 + (2476205142617843603657578125 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (1641273703951922476952099941540789 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.hi)) = N3.frac (1641273703951922476952099941540789) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2312492129481 : Int) * 390185008382548491626684088320000 ≤ (820636851973517306012868135590303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252974298779771083360450409136128 rfl
  have hInt80 : (820636851973517306012868135590303 : Int) * 1099511627776 < ((2312492129481 : Int)+1) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137210709602777408266233679183871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.lo))) = N3.frac (2312492129481) 1099511627776 := root129_rdn_cert (2312492129481 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2312492129489 : Int)-1) * 780370016765096983253368176640000 < (1641273703951922476952099941540789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417622801739200858222018129035263 rfl
  have hInt84 : (1641273703951922476952099941540789 : Int) * 1099511627776 ≤ (2312492129489 : Int) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362747215025896125031350047604736 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.hi))) = N3.frac (2312492129489) 1099511627776 := root129_rup_cert (2312492129489 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082F01.g.lo = N3.frac (2312492129481) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2312492129481 : Int) * 1099511627776 = (2312492129481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.lo))) = q11EdgeS004G017082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082F01.g.hi = N3.frac (2312492129489) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2312492129489 : Int) * 1099511627776 = (2312492129489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082F01AtanValue.hi))) = q11EdgeS004G017082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082F01.l.lo = N3.frac (1431642362699) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1431642362699 : Int) * 1099511627776 = (1431642362699 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.lo) = q11EdgeS004G017082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082F01.l.hi = N3.frac (2863284725401) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2863284725401 : Int) * 2199023255552 = (2863284725401 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082F01LogValue.hi) = q11EdgeS004G017082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082F01.a.lo = N3.frac (1503525297979) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1503525297979 : Int) * 1099511627776 = (1503525297979 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082F01AtanValue.lo = q11EdgeS004G017082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082F01.a.hi = N3.frac (1503525297981) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1503525297981 : Int) * 1099511627776 = (1503525297981 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082F01AtanValue.hi = q11EdgeS004G017082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082F01_exact : edge (q11EdgeS004G017082X + frequencyEdge 1) q11EdgeS004G017082Y = q11EdgeS004G017082F01 := by
  rw [q11EdgeS004G017082F01U_exact]
  exact q11EdgeS004G017082F01AtU_exact

end Li2Lean.P0.Q11Data
end
