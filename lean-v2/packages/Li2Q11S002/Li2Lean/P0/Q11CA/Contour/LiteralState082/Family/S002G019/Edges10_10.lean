/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082F01U : Rat := ((4892864929495456898221 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082F01LogArgument : Rat := ((23988034942363413711824409320612774352964841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082F01AtanArgument : Rat := ((4892864929495456898221 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082F01U_exact : q11EdgeS002G019082X + frequencyEdge 1 = q11EdgeS002G019082F01U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 2 + (3 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (4892864929495456898221 : Int) * 1257308437913362645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G019082X + frequencyEdge 1) = N3.frac (4892864929495456898221) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082F01U = N3.frac (4892864929495456898221) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4892864929495456898221 : Int) * 1257308437913362645000 = (4892864929495456898221 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X + frequencyEdge 1) = q11EdgeS002G019082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082F01LogArgument_exact : q11EdgeS002G019082F01U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082F01LogArgument := by
  have hBridge1 : q11EdgeS002G019082F01U = N3.frac (4892864929495456898221) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4892864929495456898221 : Int) * (4892864929495456898221 : Int) * (1580824508048140089032503051281396025000000 : Int) = (23940127218286582403518784320612774352964841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082F01U * q11EdgeS002G019082F01U) = N3.frac (23940127218286582403518784320612774352964841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01U ^ 2) = (q11EdgeS002G019082F01U * q11EdgeS002G019082F01U) := pow_two q11EdgeS002G019082F01U
  have hBridge8 : (q11EdgeS002G019082F01U ^ 2) = N3.frac (23940127218286582403518784320612774352964841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23940127218286582403518784320612774352964841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (23988034942363413711824409320612774352964841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082F01U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (23988034942363413711824409320612774352964841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082F01LogArgument = N3.frac (23988034942363413711824409320612774352964841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23988034942363413711824409320612774352964841 : Int) * 1580824508048140089032503051281396025000000 = (23988034942363413711824409320612774352964841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082F01U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082F01AtanArgument_exact : q11EdgeS002G019082F01U / q11EdgeS002G019082Y = q11EdgeS002G019082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G019082F01U = N3.frac (4892864929495456898221) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4892864929495456898221 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (4892864929495456898221 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082F01U / q11EdgeS002G019082Y) = N3.frac (4892864929495456898221) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082F01AtanArgument = N3.frac (4892864929495456898221) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4892864929495456898221 : Int) * 218878331675000000000 = (4892864929495456898221 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082F01U / q11EdgeS002G019082Y) = q11EdgeS002G019082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082F01LogK : Int := 4
def q11EdgeS002G019082F01LogDown : Rat := ((1042775590061 : Rat) / 1099511627776)
def q11EdgeS002G019082F01LogUp : Rat := ((521387795031 : Rat) / 549755813888)
def q11EdgeS002G019082F01LogY : Rat := ((-56736037715 : Rat) / 2142287217837)
theorem q11EdgeS002G019082F01LogK_exact : logRed q11EdgeS002G019082F01LogArgument = q11EdgeS002G019082F01LogK := by
  have hBridge1 : q11EdgeS002G019082F01LogArgument = N3.frac (23988034942363413711824409320612774352964841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (479351026315290617246575700773278444316761 : Int) * 23988034942363413711824409320612774352964841 + (-7273855580026718257270104439056582808070036 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082F01LogArgument.num = (23988034942363413711824409320612774352964841 : Int) ∧ q11EdgeS002G019082F01LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (479351026315290617246575700773278444316761) (-7273855580026718257270104439056582808070036) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23988034942363413711824409320612774352964841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23988034942363413711824409320612774352964841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23988034942363413711824409320612774352964841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25293192128770241424520048820502336400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23988034942363413711824409320612774352964841 : Int) * 1 * (25293192128770241424520048820502336400000000 : Int) = (23988034942363413711824409320612774352964841 : Int) * 1580824508048140089032503051281396025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082F01LogArgument / pow2z (4 : Int)) = N3.frac (23988034942363413711824409320612774352964841) (25293192128770241424520048820502336400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25293192128770241424520048820502336400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25293192128770241424520048820502336399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23988034942363413711824409320612774352964841 : Int) * 3 ≤ (4 : Int) * 25293192128770241424520048820502336400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29208663687990724562606967320171022541105477 rfl
  have hBridge42 : (q11EdgeS002G019082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25293192128770241424520048820502336400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25293192128770241424520048820502336399999999 rfl
  have hInt45 : (2 : Int) * 25293192128770241424520048820502336400000000 ≤ (23988034942363413711824409320612774352964841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21377720569549758286433130320833650258894523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G019082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23988034942363413711824409320612774352964841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G019082F01LogDown_exact : rdn (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK) = q11EdgeS002G019082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogArgument = N3.frac (23988034942363413711824409320612774352964841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25293192128770241424520048820502336400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23988034942363413711824409320612774352964841 : Int) * 1 * (25293192128770241424520048820502336400000000 : Int) = (23988034942363413711824409320612774352964841 : Int) * 1580824508048140089032503051281396025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK) = N3.frac (23988034942363413711824409320612774352964841) (25293192128770241424520048820502336400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25293192128770241424520048820502336400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042775590061 : Int) * 25293192128770241424520048820502336400000000 ≤ (23988034942363413711824409320612774352964841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20934155084855368272806884668638979207023616 rfl
  have hInt18 : (23988034942363413711824409320612774352964841 : Int) * 1099511627776 < ((1042775590061 : Int)+1) * 25293192128770241424520048820502336400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359037043914873151713164151863357192976383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK)) = N3.frac (1042775590061) 1099511627776 := root129_rdn_cert (1042775590061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F01LogDown = N3.frac (1042775590061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042775590061 : Int) * 1099511627776 = (1042775590061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK)) = q11EdgeS002G019082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F01LogUp_exact : rup (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK) = q11EdgeS002G019082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogArgument = N3.frac (23988034942363413711824409320612774352964841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25293192128770241424520048820502336400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23988034942363413711824409320612774352964841 : Int) * 1 * (25293192128770241424520048820502336400000000 : Int) = (23988034942363413711824409320612774352964841 : Int) * 1580824508048140089032503051281396025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK) = N3.frac (23988034942363413711824409320612774352964841) (25293192128770241424520048820502336400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25293192128770241424520048820502336400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042775590062 : Int)-1) * 25293192128770241424520048820502336400000000 < (23988034942363413711824409320612774352964841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20934155084855368272806884668638979207023615 rfl
  have hInt18 : (23988034942363413711824409320612774352964841 : Int) * 1099511627776 ≤ (1042775590062 : Int) * 25293192128770241424520048820502336400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4359037043914873151713164151863357192976384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK)) = N3.frac (1042775590062) 1099511627776 := root129_rup_cert (1042775590062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F01LogUp = N3.frac (521387795031) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042775590062 : Int) * 549755813888 = (521387795031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082F01LogArgument / pow2z q11EdgeS002G019082F01LogK)) = q11EdgeS002G019082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F01LogY_exact : logCoordinate q11EdgeS002G019082F01LogDown = q11EdgeS002G019082F01LogY := by
  have hBridge1 : q11EdgeS002G019082F01LogDown = N3.frac (1042775590061) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1042775590061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-56736037715 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082F01LogDown - (1 : Rat)) = N3.frac (-56736037715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1042775590061 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2142287217837 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082F01LogDown + (1 : Rat)) = N3.frac (2142287217837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56736037715 : Int) * 1099511627776 * (2142287217837 : Int) = (-56736037715 : Int) * 1099511627776 * (2142287217837 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082F01LogDown - (1 : Rat)) / (q11EdgeS002G019082F01LogDown + (1 : Rat))) = N3.frac (-56736037715) (2142287217837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082F01LogDown = ((q11EdgeS002G019082F01LogDown - (1 : Rat)) / (q11EdgeS002G019082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082F01LogDown = N3.frac (-56736037715) (2142287217837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt23 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56736037715 : Int) * 2142287217837 = (-56736037715 : Int) * 2142287217837 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082F01LogDown = q11EdgeS002G019082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082F01LogH0 : Rat := ((22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164 : Rat) / 22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339)
def q11EdgeS002G019082F01LogH1 : Rat := ((1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657 : Rat) / 4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331)
def q11EdgeS002G019082F01LogH2 : Rat := ((1063840472725517258602294861667590869024791266882442299797850980971476536224 : Rat) / 5316537343846616828306533699691492485383632506541449870495578445368023370495)
def q11EdgeS002G019082F01LogH3 : Rat := ((231814428159561330801550414674455970570258968252071 : Rat) / 1621815741256409802384604690221735239097636938637597)
def q11EdgeS002G019082F01LogH4 : Rat := ((5612478951396234880259476 : Rat) / 50483339760785732800544259)
def q11EdgeS002G019082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F01LogP1 : Rat := ((3218977975597902421225 : Rat) / 4589394523707793890958569)
def q11EdgeS002G019082F01LogP2 : Rat := ((10361819207384370075602382344056717330500625 : Rat) / 21062542094239088342657203769113444663605674527761)
def q11EdgeS002G019082F01LogP3 : Rat := ((33354467815697601425003978890471545941572009879366117228875765625 : Rat) / 96664315342665760514664249085299863370611500118935452190828699006691334009)
def q11EdgeS002G019082F01LogP4 : Rat := ((107367297286519655313093355290227732983992663078596665410581745217509117126913125390625 : Rat) / 443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121)
def q11EdgeS002G019082F01LogP5 : Rat := ((345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625 : Rat) / 2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849)
def q11EdgeS002G019082F01LogP6 : Rat := ((1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625 : Rat) / 9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081)
theorem q11EdgeS002G019082F01LogH6_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 6 0 = q11EdgeS002G019082F01LogH6 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082F01LogH5_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 5 1 = q11EdgeS002G019082F01LogH5 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3218977975597902421225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4589394523707793890958569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH6)) = q11EdgeS002G019082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 5 0 q11EdgeS002G019082F01LogH6 q11EdgeS002G019082F01LogH5 q11EdgeS002G019082F01LogH6_exact hBridge32
theorem q11EdgeS002G019082F01LogH4_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 4 2 = q11EdgeS002G019082F01LogH4 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH4 = N3.frac (5612478951396234880259476) (50483339760785732800544259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50483339760785732800544259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3218977975597902421225 : Int) * (1 : Int) * (50483339760785732800544259 : Int) = (3218977975597902421225 : Int) * 4589394523707793890958569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH5) = N3.frac (3218977975597902421225) (50483339760785732800544259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50483339760785732800544259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50483339760785732800544259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50483339760785732800544259 + (3218977975597902421225 : Int) * 9) * (50483339760785732800544259 : Int) = (5612478951396234880259476 : Int) * 9 * 50483339760785732800544259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH5)) = N3.frac (5612478951396234880259476) (50483339760785732800544259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50483339760785732800544259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50483339760785732800544259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5612478951396234880259476 : Int) * 50483339760785732800544259 = (5612478951396234880259476 : Int) * 50483339760785732800544259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH5)) = q11EdgeS002G019082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 4 1 q11EdgeS002G019082F01LogH5 q11EdgeS002G019082F01LogH4 q11EdgeS002G019082F01LogH5_exact hBridge32
theorem q11EdgeS002G019082F01LogH3_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 3 3 = q11EdgeS002G019082F01LogH3 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH3 = N3.frac (231814428159561330801550414674455970570258968252071) (1621815741256409802384604690221735239097636938637597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F01LogH4 = N3.frac (5612478951396234880259476) (50483339760785732800544259) := rfl
  have hInt19 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50483339760785732800544259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231687963036629971769229241460247891299662419805371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3218977975597902421225 : Int) * (5612478951396234880259476 : Int) * (231687963036629971769229241460247891299662419805371 : Int) = (18066446133051290331596173458297038656649778100 : Int) * 4589394523707793890958569 * 50483339760785732800544259 := rfl
  have hBridge23 : ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH4) = N3.frac (18066446133051290331596173458297038656649778100) (231687963036629971769229241460247891299662419805371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231687963036629971769229241460247891299662419805371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1621815741256409802384604690221735239097636938637597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231687963036629971769229241460247891299662419805371 + (18066446133051290331596173458297038656649778100 : Int) * 7) * (1621815741256409802384604690221735239097636938637597 : Int) = (231814428159561330801550414674455970570258968252071 : Int) * 7 * 231687963036629971769229241460247891299662419805371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH4)) = N3.frac (231814428159561330801550414674455970570258968252071) (1621815741256409802384604690221735239097636938637597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1621815741256409802384604690221735239097636938637597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1621815741256409802384604690221735239097636938637597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231814428159561330801550414674455970570258968252071 : Int) * 1621815741256409802384604690221735239097636938637597 = (231814428159561330801550414674455970570258968252071 : Int) * 1621815741256409802384604690221735239097636938637597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH4)) = q11EdgeS002G019082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 3 2 q11EdgeS002G019082F01LogH4 q11EdgeS002G019082F01LogH3 q11EdgeS002G019082F01LogH4_exact hBridge32
theorem q11EdgeS002G019082F01LogH2_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 2 4 = q11EdgeS002G019082F01LogH2 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH2 = N3.frac (1063840472725517258602294861667590869024791266882442299797850980971476536224) (5316537343846616828306533699691492485383632506541449870495578445368023370495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F01LogH3 = N3.frac (231814428159561330801550414674455970570258968252071) (1621815741256409802384604690221735239097636938637597) := rfl
  have hInt19 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1621815741256409802384604690221735239097636938637597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1063307468769323365661306739938298497076726501308289974099115689073604674099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3218977975597902421225 : Int) * (231814428159561330801550414674455970570258968252071 : Int) * (1063307468769323365661306739938298497076726501308289974099115689073604674099 : Int) = (106600791238778588197624345858474389612953114830465139747058379574372425 : Int) * 4589394523707793890958569 * 1621815741256409802384604690221735239097636938637597 := rfl
  have hBridge23 : ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH3) = N3.frac (106600791238778588197624345858474389612953114830465139747058379574372425) (1063307468769323365661306739938298497076726501308289974099115689073604674099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1063307468769323365661306739938298497076726501308289974099115689073604674099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5316537343846616828306533699691492485383632506541449870495578445368023370495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1063307468769323365661306739938298497076726501308289974099115689073604674099 + (106600791238778588197624345858474389612953114830465139747058379574372425 : Int) * 5) * (5316537343846616828306533699691492485383632506541449870495578445368023370495 : Int) = (1063840472725517258602294861667590869024791266882442299797850980971476536224 : Int) * 5 * 1063307468769323365661306739938298497076726501308289974099115689073604674099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH3)) = N3.frac (1063840472725517258602294861667590869024791266882442299797850980971476536224) (5316537343846616828306533699691492485383632506541449870495578445368023370495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5316537343846616828306533699691492485383632506541449870495578445368023370495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5316537343846616828306533699691492485383632506541449870495578445368023370495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063840472725517258602294861667590869024791266882442299797850980971476536224 : Int) * 5316537343846616828306533699691492485383632506541449870495578445368023370495 = (1063840472725517258602294861667590869024791266882442299797850980971476536224 : Int) * 5316537343846616828306533699691492485383632506541449870495578445368023370495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH3)) = q11EdgeS002G019082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 2 3 q11EdgeS002G019082F01LogH3 q11EdgeS002G019082F01LogH2 q11EdgeS002G019082F01LogH3_exact hBridge32
theorem q11EdgeS002G019082F01LogH1_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 1 5 = q11EdgeS002G019082F01LogH1 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH1 = N3.frac (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657) (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F01LogH2 = N3.frac (1063840472725517258602294861667590869024791266882442299797850980971476536224) (5316537343846616828306533699691492485383632506541449870495578445368023370495) := rfl
  have hInt19 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5316537343846616828306533699691492485383632506541449870495578445368023370495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3218977975597902421225 : Int) * (1063840472725517258602294861667590869024791266882442299797850980971476536224 : Int) * (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) = (684895810250620214072580357584496667166868367753910646055375333713963900581786578014321203790880 : Int) * 4589394523707793890958569 * 5316537343846616828306533699691492485383632506541449870495578445368023370495 := rfl
  have hBridge23 : ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH2) = N3.frac (684895810250620214072580357584496667166868367753910646055375333713963900581786578014321203790880) (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 + (684895810250620214072580357584496667166868367753910646055375333713963900581786578014321203790880 : Int) * 3) * (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) = (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657 : Int) * 3 * 4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH2)) = N3.frac (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657) (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657 : Int) * 4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 = (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657 : Int) * 4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH2)) = q11EdgeS002G019082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 1 4 q11EdgeS002G019082F01LogH2 q11EdgeS002G019082F01LogH1 q11EdgeS002G019082F01LogH2_exact hBridge32
theorem q11EdgeS002G019082F01LogH0_exact : hsum (q11EdgeS002G019082F01LogY ^ 2) 0 6 = q11EdgeS002G019082F01LogH0 := by
  have hBridge1 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt2 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge6 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge8 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F01LogH0 = N3.frac (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164) (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F01LogH1 = N3.frac (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657) (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331) := rfl
  have hInt19 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3218977975597902421225 : Int) * (1627330720539426865343230547016205406555766838199828268145294941409037559396849431691117525855925657 : Int) * (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) = (5238341748430280176607497107054896756503304473292264324488338658177877755206420674865315344711602128155694065833898869825 : Int) * 4589394523707793890958569 * 4879937474187528735387473899975862729665799909496223072497718698225970786488802935339309613956404331 := rfl
  have hBridge23 : ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH1) = N3.frac (5238341748430280176607497107054896756503304473292264324488338658177877755206420674865315344711602128155694065833898869825) (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 + (5238341748430280176607497107054896756503304473292264324488338658177877755206420674865315344711602128155694065833898869825 : Int) * 1) * (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) = (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164 : Int) * 1 * 22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH1)) = N3.frac (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164) (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164 : Int) * 22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 = (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164 : Int) * 22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F01LogY ^ 2) * q11EdgeS002G019082F01LogH1)) = q11EdgeS002G019082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 0 5 q11EdgeS002G019082F01LogH1 q11EdgeS002G019082F01LogH0 q11EdgeS002G019082F01LogH1_exact hBridge32
theorem q11EdgeS002G019082F01LogP0_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F01LogP0 := by
  have hBridge1 : q11EdgeS002G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082F01LogP1_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F01LogP1 := by
  have hBridge1 : q11EdgeS002G019082F01LogP1 = N3.frac (3218977975597902421225) (4589394523707793890958569) := rfl
  have hBridge2 : q11EdgeS002G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt4 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge8 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge10 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3218977975597902421225 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 1 * 4589394523707793890958569 := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogP0 * (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3218977975597902421225 : Int) * 4589394523707793890958569 = (3218977975597902421225 : Int) * 4589394523707793890958569 := rfl
  have hBridge19 : (q11EdgeS002G019082F01LogP0 * (q11EdgeS002G019082F01LogY ^ 2)) = q11EdgeS002G019082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 0 q11EdgeS002G019082F01LogP0 q11EdgeS002G019082F01LogP1 q11EdgeS002G019082F01LogP0_exact hBridge19
theorem q11EdgeS002G019082F01LogP2_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F01LogP2 := by
  have hBridge1 : q11EdgeS002G019082F01LogP2 = N3.frac (10361819207384370075602382344056717330500625) (21062542094239088342657203769113444663605674527761) := rfl
  have hBridge2 : q11EdgeS002G019082F01LogP1 = N3.frac (3218977975597902421225) (4589394523707793890958569) := rfl
  have hBridge3 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt4 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge8 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge10 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge9.trans hBridge8
  have hInt11 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21062542094239088342657203769113444663605674527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3218977975597902421225 : Int) * (3218977975597902421225 : Int) * (21062542094239088342657203769113444663605674527761 : Int) = (10361819207384370075602382344056717330500625 : Int) * 4589394523707793890958569 * 4589394523707793890958569 := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogP1 * (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (10361819207384370075602382344056717330500625) (21062542094239088342657203769113444663605674527761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21062542094239088342657203769113444663605674527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21062542094239088342657203769113444663605674527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10361819207384370075602382344056717330500625 : Int) * 21062542094239088342657203769113444663605674527761 = (10361819207384370075602382344056717330500625 : Int) * 21062542094239088342657203769113444663605674527761 := rfl
  have hBridge19 : (q11EdgeS002G019082F01LogP1 * (q11EdgeS002G019082F01LogY ^ 2)) = q11EdgeS002G019082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 1 q11EdgeS002G019082F01LogP1 q11EdgeS002G019082F01LogP2 q11EdgeS002G019082F01LogP1_exact hBridge19
theorem q11EdgeS002G019082F01LogP3_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F01LogP3 := by
  have hBridge1 : q11EdgeS002G019082F01LogP3 = N3.frac (33354467815697601425003978890471545941572009879366117228875765625) (96664315342665760514664249085299863370611500118935452190828699006691334009) := rfl
  have hBridge2 : q11EdgeS002G019082F01LogP2 = N3.frac (10361819207384370075602382344056717330500625) (21062542094239088342657203769113444663605674527761) := rfl
  have hBridge3 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt4 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge8 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge10 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge9.trans hBridge8
  have hInt11 : (21062542094239088342657203769113444663605674527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96664315342665760514664249085299863370611500118935452190828699006691334009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10361819207384370075602382344056717330500625 : Int) * (3218977975597902421225 : Int) * (96664315342665760514664249085299863370611500118935452190828699006691334009 : Int) = (33354467815697601425003978890471545941572009879366117228875765625 : Int) * 21062542094239088342657203769113444663605674527761 * 4589394523707793890958569 := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogP2 * (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (33354467815697601425003978890471545941572009879366117228875765625) (96664315342665760514664249085299863370611500118935452190828699006691334009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96664315342665760514664249085299863370611500118935452190828699006691334009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96664315342665760514664249085299863370611500118935452190828699006691334009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33354467815697601425003978890471545941572009879366117228875765625 : Int) * 96664315342665760514664249085299863370611500118935452190828699006691334009 = (33354467815697601425003978890471545941572009879366117228875765625 : Int) * 96664315342665760514664249085299863370611500118935452190828699006691334009 := rfl
  have hBridge19 : (q11EdgeS002G019082F01LogP2 * (q11EdgeS002G019082F01LogY ^ 2)) = q11EdgeS002G019082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 2 q11EdgeS002G019082F01LogP2 q11EdgeS002G019082F01LogP3 q11EdgeS002G019082F01LogP2_exact hBridge19
theorem q11EdgeS002G019082F01LogP4_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F01LogP4 := by
  have hBridge1 : q11EdgeS002G019082F01LogP4 = N3.frac (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625) (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121) := rfl
  have hBridge2 : q11EdgeS002G019082F01LogP3 = N3.frac (33354467815697601425003978890471545941572009879366117228875765625) (96664315342665760514664249085299863370611500118935452190828699006691334009) := rfl
  have hBridge3 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt4 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge8 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge10 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge9.trans hBridge8
  have hInt11 : (96664315342665760514664249085299863370611500118935452190828699006691334009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33354467815697601425003978890471545941572009879366117228875765625 : Int) * (3218977975597902421225 : Int) * (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 : Int) = (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625 : Int) * 96664315342665760514664249085299863370611500118935452190828699006691334009 * 4589394523707793890958569 := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogP3 * (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625) (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625 : Int) * 443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 = (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625 : Int) * 443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 := rfl
  have hBridge19 : (q11EdgeS002G019082F01LogP3 * (q11EdgeS002G019082F01LogY ^ 2)) = q11EdgeS002G019082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 3 q11EdgeS002G019082F01LogP3 q11EdgeS002G019082F01LogP4 q11EdgeS002G019082F01LogP3_exact hBridge19
theorem q11EdgeS002G019082F01LogP5_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F01LogP5 := by
  have hBridge1 : q11EdgeS002G019082F01LogP5 = N3.frac (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625) (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849) := rfl
  have hBridge2 : q11EdgeS002G019082F01LogP4 = N3.frac (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625) (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121) := rfl
  have hBridge3 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt4 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge8 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge10 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge9.trans hBridge8
  have hInt11 : (443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107367297286519655313093355290227732983992663078596665410581745217509117126913125390625 : Int) * (3218977975597902421225 : Int) * (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 : Int) = (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625 : Int) * 443630679471593521398861263634169339060527264499656642954338063475088253317163903212664510359673121 * 4589394523707793890958569 := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogP4 * (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625) (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625 : Int) * 2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 = (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625 : Int) * 2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 := rfl
  have hBridge19 : (q11EdgeS002G019082F01LogP4 * (q11EdgeS002G019082F01LogY ^ 2)) = q11EdgeS002G019082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 4 q11EdgeS002G019082F01LogP4 q11EdgeS002G019082F01LogP5 q11EdgeS002G019082F01LogP4_exact hBridge19
theorem q11EdgeS002G019082F01LogP6_exact : (q11EdgeS002G019082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F01LogP6 := by
  have hBridge1 : q11EdgeS002G019082F01LogP6 = N3.frac (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625) (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081) := rfl
  have hBridge2 : q11EdgeS002G019082F01LogP5 = N3.frac (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625) (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849) := rfl
  have hBridge3 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hInt4 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge8 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge10 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge9.trans hBridge8
  have hInt11 : (2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345612965264779201865433714263343757782139734144370367287435578516421466594563395764528619765661711416015625 : Int) * (3218977975597902421225 : Int) * (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 : Int) = (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625 : Int) * 2035996210915698925962010121559620025910643089219818139720387085988159775617625115373417322797616378178795227471992193923849 * 4589394523707793890958569 := rfl
  have hBridge15 : (q11EdgeS002G019082F01LogP5 * (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625) (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625 : Int) * 9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 = (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625 : Int) * 9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 := rfl
  have hBridge19 : (q11EdgeS002G019082F01LogP5 * (q11EdgeS002G019082F01LogY ^ 2)) = q11EdgeS002G019082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01LogY ^ 2) 5 q11EdgeS002G019082F01LogP5 q11EdgeS002G019082F01LogP6 q11EdgeS002G019082F01LogP5_exact hBridge19
def q11EdgeS002G019082F01LogPositive : QI := ⟨((747560322561 : Rat) / 274877906944), ((1495120645123 : Rat) / 549755813888)⟩
theorem q11EdgeS002G019082F01LogPositive_exact : logPos q11EdgeS002G019082F01LogArgument q11EdgeS002G019082F01LogK = q11EdgeS002G019082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082F01LogArgument q11EdgeS002G019082F01LogK q11EdgeS002G019082F01LogDown q11EdgeS002G019082F01LogUp q11EdgeS002G019082F01LogY q11EdgeS002G019082F01LogH0 q11EdgeS002G019082F01LogP6 q11EdgeS002G019082F01LogPositive
    q11EdgeS002G019082F01LogDown_exact q11EdgeS002G019082F01LogUp_exact q11EdgeS002G019082F01LogY_exact q11EdgeS002G019082F01LogH0_exact q11EdgeS002G019082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01LogDown = N3.frac (1042775590061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F01LogUp = N3.frac (521387795031) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082F01LogY = N3.frac (-56736037715) (2142287217837) := rfl
  have hBridge7 : q11EdgeS002G019082F01LogH0 = N3.frac (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164) (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339) := rfl
  have hBridge8 : q11EdgeS002G019082F01LogP6 = N3.frac (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625) (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1042775590061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042775590060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2142287217837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142287217836 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56736037715 : Int) * 1 < (0 : Int) * 2142287217837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56736037714 rfl
  have hBridge16 : q11EdgeS002G019082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082F01LogY) = N3.frac (56736037715) (2142287217837) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56736037715) (2142287217837))
  have hInt18 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56736037715 : Int) * (22401196661821118465758718834262875181773577285891291801248746284527935409549082689782455866118491762094903196257748032032164 : Int) * (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) = (-1270955138666215077856769607870819320537443161482795669025719153295443064367260726631151061165421739273133235152153639206343884797065260 : Int) * 2142287217837 * 22395958320072688185582111337155820285017073981417999536924257945869757531793876269107590550773780159966747502191914133162339 := rfl
  have hBridge22 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0) = N3.frac (-1270955138666215077856769607870819320537443161482795669025719153295443064367260726631151061165421739273133235152153639206343884797065260) (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1270955138666215077856769607870819320537443161482795669025719153295443064367260726631151061165421739273133235152153639206343884797065260 : Int) * (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) = (-2541910277332430155713539215741638641074886322965591338051438306590886128734521453262302122330843478546266470304307278412687769594130520 : Int) * 1 * 47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) = N3.frac (-2541910277332430155713539215741638641074886322965591338051438306590886128734521453262302122330843478546266470304307278412687769594130520) (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20017510042104003259796586856750934654389020182471584957020542208108207981541174387998506833697847223960226192654456737564051306897516430046886047791311878688797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56736037715 : Int) * (1112520523268407122781473348046512760547240702625514965647112467780044144701274814006680823032184282077656888500772340429931640625 : Int) * (20017510042104003259796586856750934654389020182471584957020542208108207981541174387998506833697847223960226192654456737564051306897516430046886047791311878688797 : Int) = (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * 2142287217837 * 9343989860666327145627957614733008104793957886347711986626444625469598659339393476916514921966564782183551380434169034273172263068622532820000012081 := rfl
  have hBridge32 : ((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) = N3.frac (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875) (20017510042104003259796586856750934654389020182471584957020542208108207981541174387998506833697847223960226192654456737564051306897516430046886047791311878688797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2142287217837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56736037715 : Int) * (-56736037715 : Int) * (4589394523707793890958569 : Int) = (3218977975597902421225 : Int) * 2142287217837 * 2142287217837 := rfl
  have hBridge37 : (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) = N3.frac (3218977975597902421225) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082F01LogY ^ 2) = (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogY) := pow_two q11EdgeS002G019082F01LogY
  have hBridge39 : (q11EdgeS002G019082F01LogY ^ 2) = N3.frac (3218977975597902421225) (4589394523707793890958569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4589394523707793890958569 - (3218977975597902421225 : Int) * 1) * (4589394523707793890958569 : Int) = (4586175545732195988537344 : Int) * 1 * 4589394523707793890958569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2)) = N3.frac (4586175545732195988537344) (4589394523707793890958569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20017510042104003259796586856750934654389020182471584957020542208108207981541174387998506833697847223960226192654456737564051306897516430046886047791311878688797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4589394523707793890958569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20003469862376812463775580414724129807124091967915436681948658654066621160344697759042525890022970914747099470948739380383089462767235841244846958785357909327872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4586175545732195988537344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * 4589394523707793890958569 * (20003469862376812463775580414724129807124091967915436681948658654066621160344697759042525890022970914747099470948739380383089462767235841244846958785357909327872 : Int) = (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * 20017510042104003259796586856750934654389020182471584957020542208108207981541174387998506833697847223960226192654456737564051306897516430046886047791311878688797 * (4586175545732195988537344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))) = N3.frac (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875) (20003469862376812463775580414724129807124091967915436681948658654066621160344697759042525890022970914747099470948739380383089462767235841244846958785357909327872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20003469862376812463775580414724129807124091967915436681948658654066621160344697759042525890022970914747099470948739380383089462767235841244846958785357909327872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * (10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 : Int) = (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * 1 * 20003469862376812463775580414724129807124091967915436681948658654066621160344697759042525890022970914747099470948739380383089462767235841244846958785357909327872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2)))) = N3.frac (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875) (10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G019082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G019082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((521387795031 : Int) * 1099511627776 - (1042775590061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082F01LogUp - q11EdgeS002G019082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042775590061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1042775590061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1042775590061 : Int) = (1 : Int) * 1099511627776 * (1042775590061 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082F01LogUp - q11EdgeS002G019082F01LogDown) / q11EdgeS002G019082F01LogDown) = N3.frac (1) (1042775590061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (110019084243072468550765692280982713939182505823534901750717622597366416381895837674733892395126340031109047090218066592106992045219797126846658273319468501303296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2541910277332430155713539215741638641074886322965591338051438306590886128734521453262302122330843478546266470304307278412687769594130520 : Int) * 10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 - (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * 47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743) * (110019084243072468550765692280982713939182505823534901750717622597366416381895837674733892395126340031109047090218066592106992045219797126846658273319468501303296 : Int) = (-5828823376673667762613634327535230804728700604320399824231285272906673413310394992116204228585812188780652544028917673201407040245584387329381355629661202960065 : Int) * 47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 * 10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) = N3.frac (-5828823376673667762613634327535230804728700604320399824231285272906673413310394992116204228585812188780652544028917673201407040245584387329381355629661202960065) (110019084243072468550765692280982713939182505823534901750717622597366416381895837674733892395126340031109047090218066592106992045219797126846658273319468501303296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (110019084243072468550765692280982713939182505823534901750717622597366416381895837674733892395126340031109047090218066592106992045219797126846658273319468501303296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52461187478576883578665586605540616006461384689109278560026942537959297362277907216422029683650178924135707421406777664235588095292948306487397324237570048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5828823376673667762613634327535230804728700604320399824231285272906673413310394992116204228585812188780652544028917673201407040245584387329381355629661202960065 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 110019084243072468550765692280982713939182505823534901750717622597366416381895837674733892395126340031109047090218066592106992045219797126846658273319468501303296) * (52461187478576883578665586605540616006461384689109278560026942537959297362277907216422029683650178924135707421406777664235588095292948306487397324237570048000000000000000000000 : Int) = (142673897183808077505513611802748918974021805815392764983028062291996789504177615013571979848484211863355611455136752707807538693019865326963949382083441151434941182627752964939 : Int) * 110019084243072468550765692280982713939182505823534901750717622597366416381895837674733892395126340031109047090218066592106992045219797126846658273319468501303296 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogK : Rat) * L2.lo)) = N3.frac (142673897183808077505513611802748918974021805815392764983028062291996789504177615013571979848484211863355611455136752707807538693019865326963949382083441151434941182627752964939) (52461187478576883578665586605540616006461384689109278560026942537959297362277907216422029683650178924135707421406777664235588095292948306487397324237570048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2541910277332430155713539215741638641074886322965591338051438306590886128734521453262302122330843478546266470304307278412687769594130520 : Int) * 10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 + (63120006366867881586104307578034269556637012543344316612251502352815306918136445256062653437521248086788139784809369313261420877371826171875 : Int) * 47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743) * (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 : Int) = (-1942941125557889253741664729154712469944801945867881964661756998984366149280287313451422492128936797715758056134483405097355988326592754145876698775827009059605 : Int) * 47978575240301931524700320832791918122940795795694366864111622907053063407944479264300317671835711986462632312904584787569946754977440743 * 10001734931188406231887790207362064903562045983957718340974329327033310580172348879521262945011485457373549735474369690191544731383617920622423479392678954663936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) = N3.frac (-1942941125557889253741664729154712469944801945867881964661756998984366149280287313451422492128936797715758056134483405097355988326592754145876698775827009059605) (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042775590061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1942941125557889253741664729154712469944801945867881964661756998984366149280287313451422492128936797715758056134483405097355988326592754145876698775827009059605 : Int) * 1042775590061 + (1 : Int) * 36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432) * (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 : Int) = (-1942941125522720586167772951095752377071833621991847332079489845355730757881157311518838241244854450243042067950294442876982991133023127927194768841497333807893 : Int) * 36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 * 1042775590061 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogUp - q11EdgeS002G019082F01LogDown) / q11EdgeS002G019082F01LogDown)) = N3.frac (-1942941125522720586167772951095752377071833621991847332079489845355730757881157311518838241244854450243042067950294442876982991133023127927194768841497333807893) (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17487062492858961192888528868513538668820461563036426186675647512653099120759302405474009894550059641378569140468925888078529365097649435495799108079190016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1942941125522720586167772951095752377071833621991847332079489845355730757881157311518838241244854450243042067950294442876982991133023127927194768841497333807893 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432) * (17487062492858961192888528868513538668820461563036426186675647512653099120759302405474009894550059641378569140468925888078529365097649435495799108079190016000000000000000000000 : Int) = (47557965727952795562965595536323986764259980617655333924839784725812160467932206349196697847618610710527167190571068274081371568099877656315060518872118181810039266605923217127 : Int) * 36673028081024156183588564093660904646394168607844967250239207532455472127298612558244630798375446677036349030072688864035664015073265708948886091106489500434432 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogUp - q11EdgeS002G019082F01LogDown) / q11EdgeS002G019082F01LogDown)) + ((q11EdgeS002G019082F01LogK : Rat) * L2.hi)) = N3.frac (47557965727952795562965595536323986764259980617655333924839784725812160467932206349196697847618610710527167190571068274081371568099877656315060518872118181810039266605923217127) (17487062492858961192888528868513538668820461563036426186675647512653099120759302405474009894550059641378569140468925888078529365097649435495799108079190016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52461187478576883578665586605540616006461384689109278560026942537959297362277907216422029683650178924135707421406777664235588095292948306487397324237570048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990241290244 : Int) * 52461187478576883578665586605540616006461384689109278560026942537959297362277907216422029683650178924135707421406777664235588095292948306487397324237570048000000000000000000000 ≤ (142673897183808077505513611802748918974021805815392764983028062291996789504177615013571979848484211863355611455136752707807538693019865326963949382083441151434941182627752964939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42364107242881165012533846243397975876526046815626726050658153770806266064055308886567454465564884242113898173977012435463527608764718810609076758886886161859155553290146545664 rfl
  have hInt115 : (142673897183808077505513611802748918974021805815392764983028062291996789504177615013571979848484211863355611455136752707807538693019865326963949382083441151434941182627752964939 : Int) * 1099511627776 < ((2990241290244 : Int)+1) * 52461187478576883578665586605540616006461384689109278560026942537959297362277907216422029683650178924135707421406777664235588095292948306487397324237570048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10097080235695718566131740362142640129935337873482552509368788767153031298222598329854575218085294682021809247429765228772060486528229495878320565350683886140844446709853454335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogK : Rat) * L2.lo))) = N3.frac (2990241290244) 1099511627776 := root129_rdn_cert (2990241290244 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17487062492858961192888528868513538668820461563036426186675647512653099120759302405474009894550059641378569140468925888078529365097649435495799108079190016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990241290246 : Int)-1) * 17487062492858961192888528868513538668820461563036426186675647512653099120759302405474009894550059641378569140468925888078529365097649435495799108079190016000000000000000000000 < (47557965727952795562965595536323986764259980617655333924839784725812160467932206349196697847618610710527167190571068274081371568099877656315060518872118181810039266605923217127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15072817292673367784972598180973732461953647850733098326522321754286562789648022545907531785838959687154485149215651348466198827769850788996472584639594124355875186578452119551 rfl
  have hInt119 : (47557965727952795562965595536323986764259980617655333924839784725812160467932206349196697847618610710527167190571068274081371568099877656315060518872118181810039266605923217127 : Int) * 1099511627776 ≤ (2990241290246 : Int) * 17487062492858961192888528868513538668820461563036426186675647512653099120759302405474009894550059641378569140468925888078529365097649435495799108079190016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2414245200185593407915930687539806206866813712303327860153325758366536331111279859566478108711099954224083991253274539612330537327798646499326523439595891644124813421547880448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogUp - q11EdgeS002G019082F01LogDown) / q11EdgeS002G019082F01LogDown)) + ((q11EdgeS002G019082F01LogK : Rat) * L2.hi))) = N3.frac (2990241290246) 1099511627776 := root129_rup_cert (2990241290246 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082F01LogPositive.lo = N3.frac (747560322561) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G019082F01LogPositive.hi = N3.frac (1495120645123) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990241290244 : Int) * 274877906944 = (747560322561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogK : Rat) * L2.lo))) = q11EdgeS002G019082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990241290246 : Int) * 549755813888 = (1495120645123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082F01LogY * q11EdgeS002G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082F01LogY) * q11EdgeS002G019082F01LogP6) / ((1 : Rat) - (q11EdgeS002G019082F01LogY ^ 2))))) + ((q11EdgeS002G019082F01LogUp - q11EdgeS002G019082F01LogDown) / q11EdgeS002G019082F01LogDown)) + ((q11EdgeS002G019082F01LogK : Rat) * L2.hi))) = q11EdgeS002G019082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082F01LogValue : QI := ⟨((747560322561 : Rat) / 274877906944), ((1495120645123 : Rat) / 549755813888)⟩
theorem q11EdgeS002G019082F01LogValue_exact : logI q11EdgeS002G019082F01LogArgument = q11EdgeS002G019082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082F01LogArgument q11EdgeS002G019082F01LogK q11EdgeS002G019082F01LogPositive q11EdgeS002G019082F01LogValue q11EdgeS002G019082F01LogK_exact q11EdgeS002G019082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01LogArgument = N3.frac (23988034942363413711824409320612774352964841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (23988034942363413711824409320612774352964841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23988034942363413711824409320612774352964840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F01LogPositive.lo = N3.frac (747560322561) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G019082F01LogPositive.hi = N3.frac (1495120645123) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G019082F01LogValue.lo = N3.frac (747560322561) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G019082F01LogValue.hi = N3.frac (1495120645123) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747560322561 : Int) * 274877906944 = (747560322561 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G019082F01LogPositive.lo = q11EdgeS002G019082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495120645123 : Int) * 549755813888 = (1495120645123 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G019082F01LogPositive.hi = q11EdgeS002G019082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082F01AtanMagnitude : Rat := ((4892864929495456898221 : Rat) / 218878331675000000000)
def q11EdgeS002G019082F01AtanReduced : Rat := ((218878331675000000000 : Rat) / 4892864929495456898221)
def q11EdgeS002G019082F01AtanRatio : Rat := ((218878331675000000000 : Rat) / 4892864929495456898221)
def q11EdgeS002G019082F01AtanDown : Rat := ((384263735 : Rat) / 8589934592)
def q11EdgeS002G019082F01AtanUp : Rat := ((49185758081 : Rat) / 1099511627776)
def q11EdgeS002G019082F01AtanIndex : Nat := 0
theorem q11EdgeS002G019082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082F01AtanArgument = q11EdgeS002G019082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082F01AtanArgument = N3.frac (4892864929495456898221) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (4892864929495456898221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4892864929495456898221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082F01AtanMagnitude = N3.frac (4892864929495456898221) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4892864929495456898221 : Int) * 218878331675000000000 = (4892864929495456898221 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082F01AtanArgument = q11EdgeS002G019082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082F01AtanMagnitude = q11EdgeS002G019082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G019082F01AtanMagnitude = N3.frac (4892864929495456898221) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (4892864929495456898221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4673986597820456898220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (4892864929495456898221 : Int) = (218878331675000000000 : Int) * 1 * (4892864929495456898221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082F01AtanMagnitude) = N3.frac (218878331675000000000) (4892864929495456898221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082F01AtanReduced = N3.frac (218878331675000000000) (4892864929495456898221) := rfl
  have hInt14 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 4892864929495456898221 = (218878331675000000000 : Int) * 4892864929495456898221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082F01AtanMagnitude) = q11EdgeS002G019082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082F01AtanIndex_exact : atIdx q11EdgeS002G019082F01AtanReduced = q11EdgeS002G019082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G019082F01AtanReduced = N3.frac (218878331675000000000) (4892864929495456898221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4892864929495456898221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4892864929495456898220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 4892864929495456898221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141838276095456898220 rfl
  have hBridge13 : q11EdgeS002G019082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082F01AtanIndex]
theorem q11EdgeS002G019082F01AtanRatio_exact : (q11EdgeS002G019082F01AtanReduced - (q11EdgeS002G019082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082F01AtanReduced * ((q11EdgeS002G019082F01AtanIndex : Rat) / 4)) = q11EdgeS002G019082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G019082F01AtanReduced = N3.frac (218878331675000000000) (4892864929495456898221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 4892864929495456898221) * (4892864929495456898221 : Int) = (218878331675000000000 : Int) * 4892864929495456898221 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082F01AtanReduced - ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (4892864929495456898221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4892864929495456898221 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082F01AtanReduced * ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082F01AtanReduced * ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (4892864929495456898221 : Int) = (218878331675000000000 : Int) * 4892864929495456898221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F01AtanReduced - ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F01AtanReduced * ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (4892864929495456898221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082F01AtanRatio = N3.frac (218878331675000000000) (4892864929495456898221) := rfl
  have hInt35 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4892864929495456898221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 4892864929495456898221 = (218878331675000000000 : Int) * 4892864929495456898221 := rfl
  have hBridge38 : ((q11EdgeS002G019082F01AtanReduced - ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F01AtanReduced * ((q11EdgeS002G019082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082F01AtanDown_exact : rdn q11EdgeS002G019082F01AtanRatio = q11EdgeS002G019082F01AtanDown := by
  have hBridge1 : q11EdgeS002G019082F01AtanRatio = N3.frac (218878331675000000000) (4892864929495456898221) := rfl
  have hInt2 : 0 < (4892864929495456898221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49185758080 : Int) * 4892864929495456898221 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4594671149834711624320 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((49185758080 : Int)+1) * 4892864929495456898221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298193779660745273900 rfl
  have hBridge5 : (rdn q11EdgeS002G019082F01AtanRatio) = N3.frac (49185758080) 1099511627776 := root129_rdn_cert (49185758080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49185758080 : Int) * 8589934592 = (384263735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082F01AtanRatio) = q11EdgeS002G019082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082F01AtanUp_exact : rup q11EdgeS002G019082F01AtanRatio = q11EdgeS002G019082F01AtanUp := by
  have hBridge1 : q11EdgeS002G019082F01AtanRatio = N3.frac (218878331675000000000) (4892864929495456898221) := rfl
  have hInt2 : 0 < (4892864929495456898221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49185758081 : Int)-1) * 4892864929495456898221 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4594671149834711624319 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (49185758081 : Int) * 4892864929495456898221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298193779660745273901 rfl
  have hBridge5 : (rup q11EdgeS002G019082F01AtanRatio) = N3.frac (49185758081) 1099511627776 := root129_rup_cert (49185758081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F01AtanUp = N3.frac (49185758081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49185758081 : Int) * 1099511627776 = (49185758081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082F01AtanRatio) = q11EdgeS002G019082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082F01AtanH0 : Rat := ((1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057 : Rat) / (693 * 2 ^ 330))
def q11EdgeS002G019082F01AtanH1 : Rat := ((6839271031495181394730135700184493252557720946755528299140204771364712984900492031 : Rat) / (693 * 2 ^ 264))
def q11EdgeS002G019082F01AtanH2 : Rat := ((278004689192579041511979651370107816353891219024606015833974517 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS002G019082F01AtanH3 : Rat := ((538169706008963114991692235505484408446879 : Rat) / (693 * 2 ^ 132))
def q11EdgeS002G019082F01AtanH4 : Rat := ((810327811680894919079 : Rat) / (99 * 2 ^ 66))
def q11EdgeS002G019082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F01AtanP1 : Rat := ((147658618036150225 : Rat) / (1 * 2 ^ 66))
def q11EdgeS002G019082F01AtanP2 : Rat := ((21803067480345708529084938767550625 : Rat) / (1 * 2 ^ 132))
def q11EdgeS002G019082F01AtanP3 : Rat := ((3219410813096775278740175304141988113094427792640625 : Rat) / (1 * 2 ^ 198))
def q11EdgeS002G019082F01AtanP4 : Rat := ((475373751552508563176220439588230694336127213597794269106461937890625 : Rat) / (1 * 2 ^ 264))
def q11EdgeS002G019082F01AtanP5 : Rat := ((70193031204903636949483684446197716931566418784198334024763586950440670664932119140625 : Rat) / (1 * 2 ^ 330))
def q11EdgeS002G019082F01AtanP6 : Rat := ((10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS002G019082F01AtanH6_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 6 0 = q11EdgeS002G019082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082F01AtanH5_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 5 1 = q11EdgeS002G019082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-147658618036150225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH6)) = q11EdgeS002G019082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F01AtanDown ^ 2) 5 0 q11EdgeS002G019082F01AtanH6 q11EdgeS002G019082F01AtanH5 q11EdgeS002G019082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_957215fb28109265 : q11EdgeS002G019082F01AtanH4 = N3.frac (810327811680894919079) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanH4_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 4 2 = q11EdgeS002G019082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH4 = N3.frac (810327811680894919079) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_957215fb28109265
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-147658618036150225 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-147658618036150225 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH5) = N3.frac (-147658618036150225) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-147658618036150225 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (810327811680894919079 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH5)) = N3.frac (810327811680894919079) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (810327811680894919079 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (810327811680894919079 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH5)) = q11EdgeS002G019082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F01AtanDown ^ 2) 4 1 q11EdgeS002G019082F01AtanH5 q11EdgeS002G019082F01AtanH4 q11EdgeS002G019082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8d2e1b3ab0bf7853 : q11EdgeS002G019082F01AtanH3 = N3.frac (538169706008963114991692235505484408446879) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanH3_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 3 3 = q11EdgeS002G019082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH3 = N3.frac (538169706008963114991692235505484408446879) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_8d2e1b3ab0bf7853
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F01AtanH4 = N3.frac (810327811680894919079) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_957215fb28109265
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-147658618036150225 : Int) * (810327811680894919079 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-119651884829058733470448952348062642775 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH4) = N3.frac (-119651884829058733470448952348062642775) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-119651884829058733470448952348062642775 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (538169706008963114991692235505484408446879 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH4)) = N3.frac (538169706008963114991692235505484408446879) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (538169706008963114991692235505484408446879 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (538169706008963114991692235505484408446879 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH4)) = q11EdgeS002G019082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F01AtanDown ^ 2) 3 2 q11EdgeS002G019082F01AtanH4 q11EdgeS002G019082F01AtanH3 q11EdgeS002G019082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc61911aa2433558 : q11EdgeS002G019082F01AtanH2 = N3.frac (278004689192579041511979651370107816353891219024606015833974517) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanH2_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 2 4 = q11EdgeS002G019082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH2 = N3.frac (278004689192579041511979651370107816353891219024606015833974517) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_fc61911aa2433558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F01AtanH3 = N3.frac (538169706008963114991692235505484408446879) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_8d2e1b3ab0bf7853
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147658618036150225 : Int) * (538169706008963114991692235505484408446879 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-79465395058204745133056225599720906616089929652568576397775 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH3) = N3.frac (-79465395058204745133056225599720906616089929652568576397775) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-79465395058204745133056225599720906616089929652568576397775 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (278004689192579041511979651370107816353891219024606015833974517 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH3)) = N3.frac (278004689192579041511979651370107816353891219024606015833974517) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (278004689192579041511979651370107816353891219024606015833974517 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (278004689192579041511979651370107816353891219024606015833974517 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH3)) = q11EdgeS002G019082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F01AtanDown ^ 2) 2 3 q11EdgeS002G019082F01AtanH3 q11EdgeS002G019082F01AtanH2 q11EdgeS002G019082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c701d948d3f61c70 : q11EdgeS002G019082F01AtanH1 = N3.frac (6839271031495181394730135700184493252557720946755528299140204771364712984900492031) (((693 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanH1_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 1 5 = q11EdgeS002G019082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH1 = N3.frac (6839271031495181394730135700184493252557720946755528299140204771364712984900492031) (((693 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_c701d948d3f61c70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F01AtanH2 = N3.frac (278004689192579041511979651370107816353891219024606015833974517) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_fc61911aa2433558
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147658618036150225 : Int) * (278004689192579041511979651370107816353891219024606015833974517 : Int) * (((693 * 2 ^ 264 : Nat) : Int) : Int) = (-8209957642749137838158069289274866253252866431792095897158916527237849486763265 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH2) = N3.frac (-8209957642749137838158069289274866253252866431792095897158916527237849486763265) (((693 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 264 : Nat) : Int) + (-8209957642749137838158069289274866253252866431792095897158916527237849486763265 : Int) * 3) * (((693 * 2 ^ 264 : Nat) : Int) : Int) = (6839271031495181394730135700184493252557720946755528299140204771364712984900492031 : Int) * 3 * ((693 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH2)) = N3.frac (6839271031495181394730135700184493252557720946755528299140204771364712984900492031) (((693 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (6839271031495181394730135700184493252557720946755528299140204771364712984900492031 : Int) * ((693 * 2 ^ 264 : Nat) : Int) = (6839271031495181394730135700184493252557720946755528299140204771364712984900492031 : Int) * ((693 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH2)) = q11EdgeS002G019082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F01AtanDown ^ 2) 1 4 q11EdgeS002G019082F01AtanH2 q11EdgeS002G019082F01AtanH1 q11EdgeS002G019082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f4c3d0ee161afebd : q11EdgeS002G019082F01AtanH0 = N3.frac (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057) (((693 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanH0_exact : hsum (-q11EdgeS002G019082F01AtanDown ^ 2) 0 6 = q11EdgeS002G019082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge8 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (-147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F01AtanH0 = N3.frac (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057) (((693 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_f4c3d0ee161afebd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F01AtanH1 = N3.frac (6839271031495181394730135700184493252557720946755528299140204771364712984900492031) (((693 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_c701d948d3f61c70
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147658618036150225 : Int) * (6839271031495181394730135700184493252557720946755528299140204771364712984900492031 : Int) * (((693 * 2 ^ 330 : Nat) : Int) : Int) = (-1009877308885254145029697214277012838545200012818516330223358592784505202347969452282047547531356975 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH1) = N3.frac (-1009877308885254145029697214277012838545200012818516330223358592784505202347969452282047547531356975) (((693 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 330 : Nat) : Int) + (-1009877308885254145029697214277012838545200012818516330223358592784505202347969452282047547531356975 : Int) * 1) * (((693 * 2 ^ 330 : Nat) : Int) : Int) = (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057 : Int) * 1 * ((693 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH1)) = N3.frac (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057) (((693 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057 : Int) * ((693 * 2 ^ 330 : Nat) : Int) = (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057 : Int) * ((693 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F01AtanDown ^ 2)) * q11EdgeS002G019082F01AtanH1)) = q11EdgeS002G019082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F01AtanDown ^ 2) 0 5 q11EdgeS002G019082F01AtanH1 q11EdgeS002G019082F01AtanH0 q11EdgeS002G019082F01AtanH1_exact hBridge33
theorem q11EdgeS002G019082F01AtanP0_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_12d7a147db850710 : q11EdgeS002G019082F01AtanP1 = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanP1_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP1 = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_12d7a147db850710
  have hBridge2 : q11EdgeS002G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge10 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (147658618036150225 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01AtanP0 * (q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147658618036150225 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (147658618036150225 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F01AtanP0 * (q11EdgeS002G019082F01AtanDown ^ 2)) = q11EdgeS002G019082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01AtanDown ^ 2) 0 q11EdgeS002G019082F01AtanP0 q11EdgeS002G019082F01AtanP1 q11EdgeS002G019082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3055268a4de510a5 : q11EdgeS002G019082F01AtanP2 = N3.frac (21803067480345708529084938767550625) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanP2_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP2 = N3.frac (21803067480345708529084938767550625) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_3055268a4de510a5
  have hBridge2 : q11EdgeS002G019082F01AtanP1 = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_12d7a147db850710
  have hBridge3 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge10 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147658618036150225 : Int) * (147658618036150225 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (21803067480345708529084938767550625 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01AtanP1 * (q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (21803067480345708529084938767550625) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21803067480345708529084938767550625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (21803067480345708529084938767550625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F01AtanP1 * (q11EdgeS002G019082F01AtanDown ^ 2)) = q11EdgeS002G019082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01AtanDown ^ 2) 1 q11EdgeS002G019082F01AtanP1 q11EdgeS002G019082F01AtanP2 q11EdgeS002G019082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c85e2c8c5e977bf : q11EdgeS002G019082F01AtanP3 = N3.frac (3219410813096775278740175304141988113094427792640625) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanP3_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP3 = N3.frac (3219410813096775278740175304141988113094427792640625) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_0c85e2c8c5e977bf
  have hBridge2 : q11EdgeS002G019082F01AtanP2 = N3.frac (21803067480345708529084938767550625) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_3055268a4de510a5
  have hBridge3 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge10 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21803067480345708529084938767550625 : Int) * (147658618036150225 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (3219410813096775278740175304141988113094427792640625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01AtanP2 * (q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (3219410813096775278740175304141988113094427792640625) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3219410813096775278740175304141988113094427792640625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (3219410813096775278740175304141988113094427792640625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F01AtanP2 * (q11EdgeS002G019082F01AtanDown ^ 2)) = q11EdgeS002G019082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01AtanDown ^ 2) 2 q11EdgeS002G019082F01AtanP2 q11EdgeS002G019082F01AtanP3 q11EdgeS002G019082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2165743c51f1efec : q11EdgeS002G019082F01AtanP4 = N3.frac (475373751552508563176220439588230694336127213597794269106461937890625) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanP4_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP4 = N3.frac (475373751552508563176220439588230694336127213597794269106461937890625) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2165743c51f1efec
  have hBridge2 : q11EdgeS002G019082F01AtanP3 = N3.frac (3219410813096775278740175304141988113094427792640625) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_0c85e2c8c5e977bf
  have hBridge3 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge10 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3219410813096775278740175304141988113094427792640625 : Int) * (147658618036150225 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (475373751552508563176220439588230694336127213597794269106461937890625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01AtanP3 * (q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (475373751552508563176220439588230694336127213597794269106461937890625) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475373751552508563176220439588230694336127213597794269106461937890625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (475373751552508563176220439588230694336127213597794269106461937890625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F01AtanP3 * (q11EdgeS002G019082F01AtanDown ^ 2)) = q11EdgeS002G019082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01AtanDown ^ 2) 3 q11EdgeS002G019082F01AtanP3 q11EdgeS002G019082F01AtanP4 q11EdgeS002G019082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bc8cccfb4ac8199 : q11EdgeS002G019082F01AtanP5 = N3.frac (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanP5_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP5 = N3.frac (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_7bc8cccfb4ac8199
  have hBridge2 : q11EdgeS002G019082F01AtanP4 = N3.frac (475373751552508563176220439588230694336127213597794269106461937890625) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2165743c51f1efec
  have hBridge3 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge10 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475373751552508563176220439588230694336127213597794269106461937890625 : Int) * (147658618036150225 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01AtanP4 * (q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F01AtanP4 * (q11EdgeS002G019082F01AtanDown ^ 2)) = q11EdgeS002G019082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01AtanDown ^ 2) 4 q11EdgeS002G019082F01AtanP4 q11EdgeS002G019082F01AtanP5 q11EdgeS002G019082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f12007db4fdaa2f : q11EdgeS002G019082F01AtanP6 = N3.frac (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanP6_exact : (q11EdgeS002G019082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G019082F01AtanP6 = N3.frac (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_1f12007db4fdaa2f
  have hBridge2 : q11EdgeS002G019082F01AtanP5 = N3.frac (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_7bc8cccfb4ac8199
  have hBridge3 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (384263735 : Int) * (384263735 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (147658618036150225 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F01AtanDown ^ 2) = (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanDown) := pow_two q11EdgeS002G019082F01AtanDown
  have hBridge10 : (q11EdgeS002G019082F01AtanDown ^ 2) = N3.frac (147658618036150225) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70193031204903636949483684446197716931566418784198334024763586950440670664932119140625 : Int) * (147658618036150225 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F01AtanP5 * (q11EdgeS002G019082F01AtanDown ^ 2)) = N3.frac (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F01AtanP5 * (q11EdgeS002G019082F01AtanDown ^ 2)) = q11EdgeS002G019082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F01AtanDown ^ 2) 5 q11EdgeS002G019082F01AtanP5 q11EdgeS002G019082F01AtanP6 q11EdgeS002G019082F01AtanP5_exact hBridge19
def q11EdgeS002G019082F01AtanSeries : QI := ⟨((558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Rat) / (9009 * 2 ^ 429)), ((558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Rat) / (9009 * 2 ^ 429))⟩
def q11EdgeS002G019082F01AtanShifted : QI := ⟨((558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Rat) / (9009 * 2 ^ 429)), ((558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Rat) / (9009 * 2 ^ 429))⟩
def q11EdgeS002G019082F01AtanPositive : QI := ⟨((1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309 : Rat) / (859165191650390625 * 2 ^ 429)), ((1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363 : Rat) / (859165191650390625 * 2 ^ 429))⟩
def q11EdgeS002G019082F01AtanValue : QI := ⟨((838977919039 : Rat) / 549755813888), ((13109029985 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_b018c6126ccbcf06 : q11EdgeS002G019082F01AtanSeries.lo = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a8b669cbbb7509e : q11EdgeS002G019082F01AtanSeries.hi = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanSeries_exact : atser q11EdgeS002G019082F01AtanRatio = q11EdgeS002G019082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082F01AtanRatio q11EdgeS002G019082F01AtanDown q11EdgeS002G019082F01AtanUp q11EdgeS002G019082F01AtanH0 q11EdgeS002G019082F01AtanP6 q11EdgeS002G019082F01AtanSeries
    q11EdgeS002G019082F01AtanDown_exact q11EdgeS002G019082F01AtanUp_exact q11EdgeS002G019082F01AtanH0_exact q11EdgeS002G019082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01AtanDown = N3.frac (384263735) (8589934592) := rfl
  have hBridge5 : q11EdgeS002G019082F01AtanUp = N3.frac (49185758081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082F01AtanH0 = N3.frac (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057) (((693 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_f4c3d0ee161afebd
  have hBridge7 : q11EdgeS002G019082F01AtanP6 = N3.frac (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_1f12007db4fdaa2f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (384263735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384263735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (384263735 : Int) * (1514754874965742009445114346178234593351201215596177702112835671649312923242819545341612584129444943057 : Int) * (((693 * 2 ^ 363 : Nat) : Int) : Int) = (582065365863794021595784916164531400547338745841527495537595626629198594069054150423969902500582237295945137895 : Int) * 8589934592 * ((693 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanH0) = N3.frac (582065365863794021595784916164531400547338745841527495537595626629198594069054150423969902500582237295945137895) (((693 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (384263735 : Int) * (10364605983484439726623784237915799063429345834446401881491965245445263161442511869804230872910400390625 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) = N3.frac (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) / (13 : Rat)) = N3.frac (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((582065365863794021595784916164531400547338745841527495537595626629198594069054150423969902500582237295945137895 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375 : Int) * ((693 * 2 ^ 363 : Nat) : Int)) * (((9009 * 2 ^ 429 : Nat) : Int) : Int) = (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * ((693 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanH0) - ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) / (13 : Rat))) = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((582065365863794021595784916164531400547338745841527495537595626629198594069054150423969902500582237295945137895 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (3982742207017079123734834271095653563622862338951066044293129937704988560473807598872807474026860774447021484375 : Int) * ((693 * 2 ^ 363 : Nat) : Int)) * (((9009 * 2 ^ 429 : Nat) : Int) : Int) = (558334963589495267094860965236511411528182992500948946884312750698210011469791027886871288861956252124676296014838115728924373264515 : Int) * ((693 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanH0) + ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) / (13 : Rat))) = N3.frac (558334963589495267094860965236511411528182992500948946884312750698210011469791027886871288861956252124676296014838115728924373264515) (((9009 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49185758081 : Int) * 8589934592 - (384263735 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS002G019082F01AtanUp - q11EdgeS002G019082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((558334963589495267094860965236511411528182992500948946884312750698210011469791027886871288861956252124676296014838115728924373264515 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 429 : Nat) : Int) : Int) = (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanH0) + ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F01AtanUp - q11EdgeS002G019082F01AtanDown)) = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082F01AtanSeries.lo = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b018c6126ccbcf06
  have hBridge52 : q11EdgeS002G019082F01AtanSeries.hi = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_8a8b669cbbb7509e
  have hInt53 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) = (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanH0) - ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) / (13 : Rat))) = q11EdgeS002G019082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) = (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanH0) + ((q11EdgeS002G019082F01AtanDown * q11EdgeS002G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F01AtanUp - q11EdgeS002G019082F01AtanDown)) = q11EdgeS002G019082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b23d9a906988543d : q11EdgeS002G019082F01AtanShifted.lo = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_390fa239346caea3 : q11EdgeS002G019082F01AtanShifted.hi = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanShifted_exact : atanS q11EdgeS002G019082F01AtanReduced = q11EdgeS002G019082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082F01AtanReduced q11EdgeS002G019082F01AtanRatio q11EdgeS002G019082F01AtanIndex q11EdgeS002G019082F01AtanSeries q11EdgeS002G019082F01AtanShifted
    q11EdgeS002G019082F01AtanIndex_exact q11EdgeS002G019082F01AtanRatio_exact q11EdgeS002G019082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01AtanSeries.lo = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b018c6126ccbcf06
  have hBridge5 : q11EdgeS002G019082F01AtanSeries.hi = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_8a8b669cbbb7509e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) + (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * 1) * (((9009 * 2 ^ 429 : Nat) : Int) : Int) = (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * 1 * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082F01AtanSeries.lo) = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) + (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * 1) * (((9009 * 2 ^ 429 : Nat) : Int) : Int) = (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * 1 * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082F01AtanSeries.hi) = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082F01AtanShifted.lo = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b23d9a906988543d
  have hBridge17 : q11EdgeS002G019082F01AtanShifted.hi = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_390fa239346caea3
  have hInt18 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) = (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082F01AtanSeries.lo) = q11EdgeS002G019082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) = (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082F01AtanSeries.hi) = q11EdgeS002G019082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6e0b2fa7edb933f4 : q11EdgeS002G019082F01AtanPositive.lo = N3.frac (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c34c02929583bed1 : q11EdgeS002G019082F01AtanPositive.hi = N3.frac (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS002G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F01AtanPositive_exact : atanP q11EdgeS002G019082F01AtanMagnitude = q11EdgeS002G019082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082F01AtanMagnitude q11EdgeS002G019082F01AtanReduced q11EdgeS002G019082F01AtanShifted q11EdgeS002G019082F01AtanPositive
    q11EdgeS002G019082F01AtanReduced_exact q11EdgeS002G019082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01AtanMagnitude = N3.frac (4892864929495456898221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (4892864929495456898221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4673986597820456898220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082F01AtanShifted.lo = N3.frac (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b23d9a906988543d
  have hBridge24 : q11EdgeS002G019082F01AtanShifted.hi = N3.frac (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523) (((9009 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_390fa239346caea3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) - (558334963600854392657207136859660911440573194637587774759116693387219489078714218524932676714699648114764558575094976898993944635523 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309 : Int) * 100000000000000000000 * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F01AtanShifted.hi) = N3.frac (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 429 : Nat) : Int) - (558334963589495261574780266310839746031702692762373107703025548912032474079512934227757144045258920086965137013609082345352595920765 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363 : Int) * 200000000000000000000 * ((9009 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F01AtanShifted.lo) = N3.frac (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082F01AtanPositive.lo = N3.frac (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6e0b2fa7edb933f4
  have hBridge46 : q11EdgeS002G019082F01AtanPositive.hi = N3.frac (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_c34c02929583bed1
  have hInt47 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F01AtanShifted.hi) = q11EdgeS002G019082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F01AtanShifted.lo) = q11EdgeS002G019082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082F01AtanValue_exact : atanI q11EdgeS002G019082F01AtanArgument = q11EdgeS002G019082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082F01AtanArgument q11EdgeS002G019082F01AtanMagnitude q11EdgeS002G019082F01AtanPositive q11EdgeS002G019082F01AtanValue
    q11EdgeS002G019082F01AtanMagnitude_exact q11EdgeS002G019082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01AtanArgument = N3.frac (4892864929495456898221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (4892864929495456898221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4892864929495456898221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F01AtanPositive.lo = N3.frac (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6e0b2fa7edb933f4
  have hBridge10 : q11EdgeS002G019082F01AtanPositive.hi = N3.frac (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_c34c02929583bed1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677955838078 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) ≤ (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 89066135197621936069606879534871100711599141556879299686912227707286283772252240224985498328056447611146765753043966158745441924152645642075766784 rfl
  have hInt13 : (1817713837890687260316146478538761837210388813072351526524364875115442032880987694314560085878940607788553690616950087640994630782312338655469059309 : Int) * 1099511627776 < ((1677955838078 : Int)+1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1102024509368647989521954122478575758851220416208162601220167971618138070877333542682840421042222552627243080073643120833863018875847354357924233215 rfl
  have hBridge14 : (rdn q11EdgeS002G019082F01AtanPositive.lo) = N3.frac (1677955838078) 1099511627776 := root129_rdn_cert (1677955838078 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677955838080 : Int)-1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) < (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89066720568125898917238588457461963842321906084575208133250377438055721860558938369909553451213249578716218811169523309597438927365871714265202687 rfl
  have hInt17 : (1817713837891770551479102175000883535407155221547996331456648114337524060679972070330372801511807746758234214024215405386331148332173885357521945363 : Int) * 1099511627776 ≤ (1677955838080 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1102023923998144026674322413555984895720497651680466692773829821887368632789026844537916365919065750659673627015517563683011021872634128285734797312 rfl
  have hBridge18 : (rup q11EdgeS002G019082F01AtanPositive.hi) = N3.frac (1677955838080) 1099511627776 := root129_rup_cert (1677955838080 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082F01AtanValue.lo = N3.frac (838977919039) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082F01AtanValue.hi = N3.frac (13109029985) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677955838078 : Int) * 549755813888 = (838977919039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082F01AtanPositive.lo) = q11EdgeS002G019082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677955838080 : Int) * 8589934592 = (13109029985 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082F01AtanPositive.hi) = q11EdgeS002G019082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082F01 : EV := ⟨⟨((1831634618669 : Rat) / 1099511627776), ((915817309337 : Rat) / 549755813888)⟩, ⟨((747560322561 : Rat) / 549755813888), ((1495120645123 : Rat) / 1099511627776)⟩, ⟨((838977919039 : Rat) / 549755813888), ((13109029985 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS002G019082F01AtU_exact : edge q11EdgeS002G019082F01U q11EdgeS002G019082Y = q11EdgeS002G019082F01 := by
  refine q11Edge082_exact q11EdgeS002G019082F01U q11EdgeS002G019082Y q11EdgeS002G019082F01LogArgument q11EdgeS002G019082F01AtanArgument q11EdgeS002G019082F01LogValue q11EdgeS002G019082F01AtanValue q11EdgeS002G019082F01
    q11EdgeS002G019082F01LogArgument_exact q11EdgeS002G019082F01AtanArgument_exact q11EdgeS002G019082F01LogValue_exact q11EdgeS002G019082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F01U = N3.frac (4892864929495456898221) (1257308437913362645000) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (4892864929495456898221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4892864929495456898221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082F01LogValue.lo = N3.frac (747560322561) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G019082F01LogValue.hi = N3.frac (1495120645123) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747560322561 : Int) * (549755813888 : Int) = (747560322561 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) = N3.frac (747560322561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495120645123 : Int) * (1099511627776 : Int) = (1495120645123 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) = N3.frac (1495120645123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082F01AtanValue.lo = N3.frac (838977919039) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082F01AtanValue.hi = N3.frac (13109029985) (8589934592) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747560322561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197804508673 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) - (1 : Rat)) = N3.frac (197804508673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13041747614968124477978705920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4892864929495456898221 : Int) * (197804508673 : Int) * (13041747614968124477978705920000 : Int) = (18260957422305691274306669297561 : Int) * 1257308437913362645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) - (1 : Rat))) = N3.frac (18260957422305691274306669297561) (13041747614968124477978705920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (838977919039 : Int) * (2160039448729095616665223168 : Int) = (573856522598186060188515625 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.lo) = N3.frac (573856522598186060188515625) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13041747614968124477978705920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((18260957422305691274306669297561 : Int) * 2160039448729095616665223168 + (573856522598186060188515625 : Int) * 13041747614968124477978705920000) * (691212623593310597332871413760000 : Int) = (1151464830613621176798578472770733 : Int) * 13041747614968124477978705920000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.lo)) = N3.frac (1151464830613621176798578472770733) (691212623593310597332871413760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495120645123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395609017347 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) - (1 : Rat)) = N3.frac (395609017347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4892864929495456898221 : Int) * (395609017347 : Int) * (1382425247186621194665742827520000 : Int) = (1935661486769296140006002402439687 : Int) * 1257308437913362645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) - (1 : Rat))) = N3.frac (1935661486769296140006002402439687) (1382425247186621194665742827520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33750616386392119010394112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (13109029985 : Int) * (33750616386392119010394112 : Int) = (8966508165607344608984375 : Int) * 251461687582672529 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.hi) = N3.frac (8966508165607344608984375) (33750616386392119010394112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33750616386392119010394112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1935661486769296140006002402439687 : Int) * 33750616386392119010394112 + (8966508165607344608984375 : Int) * 1382425247186621194665742827520000) * (1382425247186621194665742827520000 : Int) = (2302929661232572975190002402439687 : Int) * 1382425247186621194665742827520000 * 33750616386392119010394112 := rfl
  have hBridge77 : ((q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.hi)) = N3.frac (2302929661232572975190002402439687) (1382425247186621194665742827520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691212623593310597332871413760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1831634618669 : Int) * 691212623593310597332871413760000 ≤ (1151464830613621176798578472770733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266248534559160677912214197239808 rfl
  have hInt80 : (1151464830613621176798578472770733 : Int) * 1099511627776 < ((1831634618669 : Int)+1) * 691212623593310597332871413760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424964089034149919420657216520191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.lo))) = N3.frac (1831634618669) 1099511627776 := root129_rdn_cert (1831634618669 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382425247186621194665742827520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1831634618674 : Int)-1) * 1382425247186621194665742827520000 < (2302929661232572975190002402439687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863876504979238806930876752986111 rfl
  have hInt84 : (2302929661232572975190002402439687 : Int) * 1099511627776 ≤ (1831634618674 : Int) * 1382425247186621194665742827520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518548742207382387734866074533888 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.hi))) = N3.frac (1831634618674) 1099511627776 := root129_rup_cert (1831634618674 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082F01.g.lo = N3.frac (1831634618669) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1831634618669 : Int) * 1099511627776 = (1831634618669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.lo))) = q11EdgeS002G019082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082F01.g.hi = N3.frac (915817309337) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1831634618674 : Int) * 549755813888 = (915817309337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F01AtanValue.hi))) = q11EdgeS002G019082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082F01.l.lo = N3.frac (747560322561) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747560322561 : Int) * 549755813888 = (747560322561 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.lo) = q11EdgeS002G019082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082F01.l.hi = N3.frac (1495120645123) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495120645123 : Int) * 1099511627776 = (1495120645123 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F01LogValue.hi) = q11EdgeS002G019082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082F01.a.lo = N3.frac (838977919039) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838977919039 : Int) * 549755813888 = (838977919039 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082F01AtanValue.lo = q11EdgeS002G019082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082F01.a.hi = N3.frac (13109029985) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (13109029985 : Int) * 8589934592 = (13109029985 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS002G019082F01AtanValue.hi = q11EdgeS002G019082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082F01_exact : edge (q11EdgeS002G019082X + frequencyEdge 1) q11EdgeS002G019082Y = q11EdgeS002G019082F01 := by
  rw [q11EdgeS002G019082F01U_exact]
  exact q11EdgeS002G019082F01AtU_exact

end Li2Lean.P0.Q11Data
end
