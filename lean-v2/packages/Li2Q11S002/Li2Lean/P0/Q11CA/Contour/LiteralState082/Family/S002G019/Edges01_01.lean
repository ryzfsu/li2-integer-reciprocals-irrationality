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
def q11EdgeS002G019082P01U : Rat := ((1267705804203950969423 : Rat) / 628654218956681322500)
def q11EdgeS002G019082P01LogArgument : Rat := ((1619054937031593898455929510112581480952929 : Rat) / 395206127012035022258125762820349006250000)
def q11EdgeS002G019082P01AtanArgument : Rat := ((1267705804203950969423 : Rat) / 109439165837500000000)
theorem q11EdgeS002G019082P01U_exact : q11EdgeS002G019082X - pinnedEdge 1 = q11EdgeS002G019082P01U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (12 : Int) * 1257308437913362645000) * (628654218956681322500 : Int) = (1267705804203950969423 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 1) = N3.frac (1267705804203950969423) (628654218956681322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P01U = N3.frac (1267705804203950969423) (628654218956681322500) := rfl
  have hInt9 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1267705804203950969423 : Int) * 628654218956681322500 = (1267705804203950969423 : Int) * 628654218956681322500 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 1) = q11EdgeS002G019082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P01LogArgument_exact : q11EdgeS002G019082P01U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P01LogArgument := by
  have hBridge1 : q11EdgeS002G019082P01U = N3.frac (1267705804203950969423) (628654218956681322500) := rfl
  have hInt2 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267705804203950969423 : Int) * (1267705804203950969423 : Int) * (395206127012035022258125762820349006250000 : Int) = (1607078006012386071379523260112581480952929 : Int) * 628654218956681322500 * 628654218956681322500 := rfl
  have hBridge6 : (q11EdgeS002G019082P01U * q11EdgeS002G019082P01U) = N3.frac (1607078006012386071379523260112581480952929) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01U ^ 2) = (q11EdgeS002G019082P01U * q11EdgeS002G019082P01U) := pow_two q11EdgeS002G019082P01U
  have hBridge8 : (q11EdgeS002G019082P01U ^ 2) = N3.frac (1607078006012386071379523260112581480952929) (395206127012035022258125762820349006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1607078006012386071379523260112581480952929 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 395206127012035022258125762820349006250000) * (395206127012035022258125762820349006250000 : Int) = (1619054937031593898455929510112581480952929 : Int) * 395206127012035022258125762820349006250000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P01U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (1619054937031593898455929510112581480952929) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P01LogArgument = N3.frac (1619054937031593898455929510112581480952929) (395206127012035022258125762820349006250000) := rfl
  have hInt23 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1619054937031593898455929510112581480952929 : Int) * 395206127012035022258125762820349006250000 = (1619054937031593898455929510112581480952929 : Int) * 395206127012035022258125762820349006250000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P01U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P01AtanArgument_exact : q11EdgeS002G019082P01U / q11EdgeS002G019082Y = q11EdgeS002G019082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P01U = N3.frac (1267705804203950969423) (628654218956681322500) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1267705804203950969423 : Int) * 251461687582672529 * (109439165837500000000 : Int) = (1267705804203950969423 : Int) * 628654218956681322500 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P01U / q11EdgeS002G019082Y) = N3.frac (1267705804203950969423) (109439165837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P01AtanArgument = N3.frac (1267705804203950969423) (109439165837500000000) := rfl
  have hInt10 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1267705804203950969423 : Int) * 109439165837500000000 = (1267705804203950969423 : Int) * 109439165837500000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P01U / q11EdgeS002G019082Y) = q11EdgeS002G019082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P01LogK : Int := 2
def q11EdgeS002G019082P01LogDown : Rat := ((563051028185 : Rat) / 549755813888)
def q11EdgeS002G019082P01LogUp : Rat := ((1126102056371 : Rat) / 1099511627776)
def q11EdgeS002G019082P01LogY : Rat := ((13295214297 : Rat) / 1112806842073)
theorem q11EdgeS002G019082P01LogK_exact : logRed q11EdgeS002G019082P01LogArgument = q11EdgeS002G019082P01LogK := by
  have hBridge1 : q11EdgeS002G019082P01LogArgument = N3.frac (1619054937031593898455929510112581480952929) (395206127012035022258125762820349006250000) := rfl
  have hInt2 : (395206127012035022258125762820349006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (29031684052639642289288454458675759645169 : Int) * 1619054937031593898455929510112581480952929 + (-118935128235843919223344318057836537434885 : Int) * 395206127012035022258125762820349006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P01LogArgument.num = (1619054937031593898455929510112581480952929 : Int) ∧ q11EdgeS002G019082P01LogArgument.den = (395206127012035022258125762820349006250000 : Nat) := N3.canonical hInt2 (29031684052639642289288454458675759645169) (-118935128235843919223344318057836537434885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1619054937031593898455929510112581480952929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1619054937031593898455929510112581480952929 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1619054937031593898455929510112581480952929 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395206127012035022258125762820349006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395206127012035022258125762820349006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395206127012035022258125762820349006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1619054937031593898455929510112581480952929 : Int) * 1 * (1580824508048140089032503051281396025000000 : Int) = (1619054937031593898455929510112581480952929 : Int) * 395206127012035022258125762820349006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P01LogArgument / pow2z (2 : Int)) = N3.frac (1619054937031593898455929510112581480952929) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1619054937031593898455929510112581480952929 : Int) * 3 ≤ (4 : Int) * 1580824508048140089032503051281396025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1466133221097778660762223674787839657141213 rfl
  have hBridge42 : (q11EdgeS002G019082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt45 : (2 : Int) * 1580824508048140089032503051281396025000000 ≤ (1619054937031593898455929510112581480952929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695515794998501517302782427774952392858787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1619054937031593898455929510112581480952929 : Int) - (Nat.log2 395206127012035022258125762820349006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G019082P01LogDown_exact : rdn (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK) = q11EdgeS002G019082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogArgument = N3.frac (1619054937031593898455929510112581480952929) (395206127012035022258125762820349006250000) := rfl
  have hInt10 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1619054937031593898455929510112581480952929 : Int) * 1 * (1580824508048140089032503051281396025000000 : Int) = (1619054937031593898455929510112581480952929 : Int) * 395206127012035022258125762820349006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK) = N3.frac (1619054937031593898455929510112581480952929) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1580824508048140089032503051281396025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126102056370 : Int) * 1580824508048140089032503051281396025000000 ≤ (1619054937031593898455929510112581480952929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272819617732138846719089863143775174955904 rfl
  have hInt18 : (1619054937031593898455929510112581480952929 : Int) * 1099511627776 < ((1126102056370 : Int)+1) * 1580824508048140089032503051281396025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308004890316001242313413188137620850044095 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK)) = N3.frac (1126102056370) 1099511627776 := root129_rdn_cert (1126102056370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P01LogDown = N3.frac (563051028185) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126102056370 : Int) * 549755813888 = (563051028185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK)) = q11EdgeS002G019082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P01LogUp_exact : rup (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK) = q11EdgeS002G019082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogArgument = N3.frac (1619054937031593898455929510112581480952929) (395206127012035022258125762820349006250000) := rfl
  have hInt10 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1619054937031593898455929510112581480952929 : Int) * 1 * (1580824508048140089032503051281396025000000 : Int) = (1619054937031593898455929510112581480952929 : Int) * 395206127012035022258125762820349006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK) = N3.frac (1619054937031593898455929510112581480952929) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1580824508048140089032503051281396025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126102056371 : Int)-1) * 1580824508048140089032503051281396025000000 < (1619054937031593898455929510112581480952929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272819617732138846719089863143775174955903 rfl
  have hInt18 : (1619054937031593898455929510112581480952929 : Int) * 1099511627776 ≤ (1126102056371 : Int) * 1580824508048140089032503051281396025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308004890316001242313413188137620850044096 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK)) = N3.frac (1126102056371) 1099511627776 := root129_rup_cert (1126102056371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P01LogUp = N3.frac (1126102056371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126102056371 : Int) * 1099511627776 = (1126102056371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P01LogArgument / pow2z q11EdgeS002G019082P01LogK)) = q11EdgeS002G019082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P01LogY_exact : logCoordinate q11EdgeS002G019082P01LogDown = q11EdgeS002G019082P01LogY := by
  have hBridge1 : q11EdgeS002G019082P01LogDown = N3.frac (563051028185) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((563051028185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (13295214297 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P01LogDown - (1 : Rat)) = N3.frac (13295214297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((563051028185 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1112806842073 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P01LogDown + (1 : Rat)) = N3.frac (1112806842073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13295214297 : Int) * 549755813888 * (1112806842073 : Int) = (13295214297 : Int) * 549755813888 * (1112806842073 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P01LogDown - (1 : Rat)) / (q11EdgeS002G019082P01LogDown + (1 : Rat))) = N3.frac (13295214297) (1112806842073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P01LogDown = ((q11EdgeS002G019082P01LogDown - (1 : Rat)) / (q11EdgeS002G019082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P01LogDown = N3.frac (13295214297) (1112806842073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt23 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13295214297 : Int) * 1112806842073 = (13295214297 : Int) * 1112806842073 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P01LogDown = q11EdgeS002G019082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P01LogH0 : Rat := ((1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108 : Rat) / 1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865)
def q11EdgeS002G019082P01LogH1 : Rat := ((905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281 : Rat) / 2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555)
def q11EdgeS002G019082P01LogH2 : Rat := ((146235808741751428920336000521765819310363839113171793314164367273900094048 : Rat) / 731104493177024736856829792003968846947675150544169192317094329047573981265)
def q11EdgeS002G019082P01LogH3 : Rat := ((16870193077242174045611340237018095055848881336151 : Rat) / 118078240799889233892584112594913134530346587376557)
def q11EdgeS002G019082P01LogH4 : Rat := ((13623320609918138771148500 : Rat) / 122595567708683793530795571)
def q11EdgeS002G019082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P01LogP1 : Rat := ((176762723203153204209 : Rat) / 1238339067764482762937329)
def q11EdgeS002G019082P01LogP2 : Rat := ((31245060314194556165587026594383655315681 : Rat) / 1533483646751808232371222241492378370523981654241)
def q11EdgeS002G019082P01LogP3 : Rat := ((5522961947783799418137690084360292652383134700201410552901329 : Rat) / 1898972709550713602225531927283035966097857533880958941083361893630062289)
def q11EdgeS002G019082P01LogP4 : Rat := ((976253794037655616852492286416446574499736299223983192029345615842278287764493761 : Rat) / 2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081)
def q11EdgeS002G019082P01LogP5 : Rat := ((172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049 : Rat) / 2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649)
def q11EdgeS002G019082P01LogP6 : Rat := ((30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241 : Rat) / 3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521)
theorem q11EdgeS002G019082P01LogH6_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 6 0 = q11EdgeS002G019082P01LogH6 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P01LogH5_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 5 1 = q11EdgeS002G019082P01LogH5 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (176762723203153204209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1238339067764482762937329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH6)) = q11EdgeS002G019082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 5 0 q11EdgeS002G019082P01LogH6 q11EdgeS002G019082P01LogH5 q11EdgeS002G019082P01LogH6_exact hBridge32
theorem q11EdgeS002G019082P01LogH4_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 4 2 = q11EdgeS002G019082P01LogH4 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH4 = N3.frac (13623320609918138771148500) (122595567708683793530795571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13621729745409310392310619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (176762723203153204209 : Int) * (1 : Int) * (13621729745409310392310619 : Int) = (176762723203153204209 : Int) * 1238339067764482762937329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH5) = N3.frac (176762723203153204209) (13621729745409310392310619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13621729745409310392310619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122595567708683793530795571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13621729745409310392310619 + (176762723203153204209 : Int) * 9) * (122595567708683793530795571 : Int) = (13623320609918138771148500 : Int) * 9 * 13621729745409310392310619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH5)) = N3.frac (13623320609918138771148500) (122595567708683793530795571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122595567708683793530795571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122595567708683793530795571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13623320609918138771148500 : Int) * 122595567708683793530795571 = (13623320609918138771148500 : Int) * 122595567708683793530795571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH5)) = q11EdgeS002G019082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 4 1 q11EdgeS002G019082P01LogH5 q11EdgeS002G019082P01LogH4 q11EdgeS002G019082P01LogH5_exact hBridge32
theorem q11EdgeS002G019082P01LogH3_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 3 3 = q11EdgeS002G019082P01LogH3 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH3 = N3.frac (16870193077242174045611340237018095055848881336151) (118078240799889233892584112594913134530346587376557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P01LogH4 = N3.frac (13623320609918138771148500) (122595567708683793530795571) := rfl
  have hInt19 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122595567708683793530795571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16868320114269890556083444656416162075763798196651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (176762723203153204209 : Int) * (13623320609918138771148500 : Int) * (16868320114269890556083444656416162075763798196651 : Int) = (267566138897641361127940085990425726440448500 : Int) * 1238339067764482762937329 * 122595567708683793530795571 := rfl
  have hBridge23 : ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH4) = N3.frac (267566138897641361127940085990425726440448500) (16868320114269890556083444656416162075763798196651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16868320114269890556083444656416162075763798196651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118078240799889233892584112594913134530346587376557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16868320114269890556083444656416162075763798196651 + (267566138897641361127940085990425726440448500 : Int) * 7) * (118078240799889233892584112594913134530346587376557 : Int) = (16870193077242174045611340237018095055848881336151 : Int) * 7 * 16868320114269890556083444656416162075763798196651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH4)) = N3.frac (16870193077242174045611340237018095055848881336151) (118078240799889233892584112594913134530346587376557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118078240799889233892584112594913134530346587376557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118078240799889233892584112594913134530346587376557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16870193077242174045611340237018095055848881336151 : Int) * 118078240799889233892584112594913134530346587376557 = (16870193077242174045611340237018095055848881336151 : Int) * 118078240799889233892584112594913134530346587376557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH4)) = q11EdgeS002G019082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 3 2 q11EdgeS002G019082P01LogH4 q11EdgeS002G019082P01LogH3 q11EdgeS002G019082P01LogH4_exact hBridge32
theorem q11EdgeS002G019082P01LogH2_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 2 4 = q11EdgeS002G019082P01LogH2 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH2 = N3.frac (146235808741751428920336000521765819310363839113171793314164367273900094048) (731104493177024736856829792003968846947675150544169192317094329047573981265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P01LogH3 = N3.frac (16870193077242174045611340237018095055848881336151) (118078240799889233892584112594913134530346587376557) := rfl
  have hInt19 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118078240799889233892584112594913134530346587376557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146220898635404947371365958400793769389535030108833838463418865809514796253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (176762723203153204209 : Int) * (16870193077242174045611340237018095055848881336151 : Int) * (146220898635404947371365958400793769389535030108833838463418865809514796253 : Int) = (2982021269296309794008424194409984165761800867590970149100292877059559 : Int) * 1238339067764482762937329 * 118078240799889233892584112594913134530346587376557 := rfl
  have hBridge23 : ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH3) = N3.frac (2982021269296309794008424194409984165761800867590970149100292877059559) (146220898635404947371365958400793769389535030108833838463418865809514796253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146220898635404947371365958400793769389535030108833838463418865809514796253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (731104493177024736856829792003968846947675150544169192317094329047573981265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146220898635404947371365958400793769389535030108833838463418865809514796253 + (2982021269296309794008424194409984165761800867590970149100292877059559 : Int) * 5) * (731104493177024736856829792003968846947675150544169192317094329047573981265 : Int) = (146235808741751428920336000521765819310363839113171793314164367273900094048 : Int) * 5 * 146220898635404947371365958400793769389535030108833838463418865809514796253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH3)) = N3.frac (146235808741751428920336000521765819310363839113171793314164367273900094048) (731104493177024736856829792003968846947675150544169192317094329047573981265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (731104493177024736856829792003968846947675150544169192317094329047573981265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (731104493177024736856829792003968846947675150544169192317094329047573981265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146235808741751428920336000521765819310363839113171793314164367273900094048 : Int) * 731104493177024736856829792003968846947675150544169192317094329047573981265 = (146235808741751428920336000521765819310363839113171793314164367273900094048 : Int) * 731104493177024736856829792003968846947675150544169192317094329047573981265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH3)) = q11EdgeS002G019082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 2 3 q11EdgeS002G019082P01LogH3 q11EdgeS002G019082P01LogH2 q11EdgeS002G019082P01LogH3_exact hBridge32
theorem q11EdgeS002G019082P01LogH1_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 1 5 = q11EdgeS002G019082P01LogH1 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH1 = N3.frac (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281) (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P01LogH2 = N3.frac (146235808741751428920336000521765819310363839113171793314164367273900094048) (731104493177024736856829792003968846947675150544169192317094329047573981265) := rfl
  have hInt19 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (731104493177024736856829792003968846947675150544169192317094329047573981265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (905355256519261461415074586467758699754604874929753103811483827906060779923391476703636926215141185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (176762723203153204209 : Int) * (146235808741751428920336000521765819310363839113171793314164367273900094048 : Int) * (905355256519261461415074586467758699754604874929753103811483827906060779923391476703636926215141185 : Int) = (25849039783007459481080836910927314896518516362012691910452298817757842050866475145997649448032 : Int) * 1238339067764482762937329 * 731104493177024736856829792003968846947675150544169192317094329047573981265 := rfl
  have hBridge23 : ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH2) = N3.frac (25849039783007459481080836910927314896518516362012691910452298817757842050866475145997649448032) (905355256519261461415074586467758699754604874929753103811483827906060779923391476703636926215141185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (905355256519261461415074586467758699754604874929753103811483827906060779923391476703636926215141185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 905355256519261461415074586467758699754604874929753103811483827906060779923391476703636926215141185 + (25849039783007459481080836910927314896518516362012691910452298817757842050866475145997649448032 : Int) * 3) * (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 : Int) = (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281 : Int) * 3 * 905355256519261461415074586467758699754604874929753103811483827906060779923391476703636926215141185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH2)) = N3.frac (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281) (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281 : Int) * 2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 = (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281 : Int) * 2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH2)) = q11EdgeS002G019082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 1 4 q11EdgeS002G019082P01LogH2 q11EdgeS002G019082P01LogH1 q11EdgeS002G019082P01LogH2_exact hBridge32
theorem q11EdgeS002G019082P01LogH0_exact : hsum (q11EdgeS002G019082P01LogY ^ 2) 0 6 = q11EdgeS002G019082P01LogH0 := by
  have hBridge1 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt2 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge6 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge8 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P01LogH0 = N3.frac (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108) (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P01LogH1 = N3.frac (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281) (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555) := rfl
  have hInt19 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (176762723203153204209 : Int) * (905432803638610483793517828978491481699294430478839141887215184802514053449544076129074919163485281 : Int) * (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) = (53348922682875557435603871683466425079473922853532516121750492265905451139339921614040716919379579911686618582386249243 : Int) * 1238339067764482762937329 * 2716065769557784384245223759403276099263814624789259311434451483718182339770174430110910778645423555 := rfl
  have hBridge23 : ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH1) = N3.frac (53348922682875557435603871683466425079473922853532516121750492265905451139339921614040716919379579911686618582386249243) (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 + (53348922682875557435603871683466425079473922853532516121750492265905451139339921614040716919379579911686618582386249243 : Int) * 1) * (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) = (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108 : Int) * 1 * 1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH1)) = N3.frac (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108) (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108 : Int) * 1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 = (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108 : Int) * 1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P01LogY ^ 2) * q11EdgeS002G019082P01LogH1)) = q11EdgeS002G019082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 0 5 q11EdgeS002G019082P01LogH1 q11EdgeS002G019082P01LogH0 q11EdgeS002G019082P01LogH1_exact hBridge32
theorem q11EdgeS002G019082P01LogP0_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P01LogP0 := by
  have hBridge1 : q11EdgeS002G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P01LogP1_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P01LogP1 := by
  have hBridge1 : q11EdgeS002G019082P01LogP1 = N3.frac (176762723203153204209) (1238339067764482762937329) := rfl
  have hBridge2 : q11EdgeS002G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt4 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge8 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge10 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (176762723203153204209 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1 * 1238339067764482762937329 := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogP0 * (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176762723203153204209 : Int) * 1238339067764482762937329 = (176762723203153204209 : Int) * 1238339067764482762937329 := rfl
  have hBridge19 : (q11EdgeS002G019082P01LogP0 * (q11EdgeS002G019082P01LogY ^ 2)) = q11EdgeS002G019082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 0 q11EdgeS002G019082P01LogP0 q11EdgeS002G019082P01LogP1 q11EdgeS002G019082P01LogP0_exact hBridge19
theorem q11EdgeS002G019082P01LogP2_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P01LogP2 := by
  have hBridge1 : q11EdgeS002G019082P01LogP2 = N3.frac (31245060314194556165587026594383655315681) (1533483646751808232371222241492378370523981654241) := rfl
  have hBridge2 : q11EdgeS002G019082P01LogP1 = N3.frac (176762723203153204209) (1238339067764482762937329) := rfl
  have hBridge3 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt4 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge8 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge10 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge9.trans hBridge8
  have hInt11 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1533483646751808232371222241492378370523981654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176762723203153204209 : Int) * (176762723203153204209 : Int) * (1533483646751808232371222241492378370523981654241 : Int) = (31245060314194556165587026594383655315681 : Int) * 1238339067764482762937329 * 1238339067764482762937329 := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogP1 * (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (31245060314194556165587026594383655315681) (1533483646751808232371222241492378370523981654241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1533483646751808232371222241492378370523981654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1533483646751808232371222241492378370523981654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31245060314194556165587026594383655315681 : Int) * 1533483646751808232371222241492378370523981654241 = (31245060314194556165587026594383655315681 : Int) * 1533483646751808232371222241492378370523981654241 := rfl
  have hBridge19 : (q11EdgeS002G019082P01LogP1 * (q11EdgeS002G019082P01LogY ^ 2)) = q11EdgeS002G019082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 1 q11EdgeS002G019082P01LogP1 q11EdgeS002G019082P01LogP2 q11EdgeS002G019082P01LogP1_exact hBridge19
theorem q11EdgeS002G019082P01LogP3_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P01LogP3 := by
  have hBridge1 : q11EdgeS002G019082P01LogP3 = N3.frac (5522961947783799418137690084360292652383134700201410552901329) (1898972709550713602225531927283035966097857533880958941083361893630062289) := rfl
  have hBridge2 : q11EdgeS002G019082P01LogP2 = N3.frac (31245060314194556165587026594383655315681) (1533483646751808232371222241492378370523981654241) := rfl
  have hBridge3 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt4 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge8 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge10 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge9.trans hBridge8
  have hInt11 : (1533483646751808232371222241492378370523981654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1898972709550713602225531927283035966097857533880958941083361893630062289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31245060314194556165587026594383655315681 : Int) * (176762723203153204209 : Int) * (1898972709550713602225531927283035966097857533880958941083361893630062289 : Int) = (5522961947783799418137690084360292652383134700201410552901329 : Int) * 1533483646751808232371222241492378370523981654241 * 1238339067764482762937329 := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogP2 * (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (5522961947783799418137690084360292652383134700201410552901329) (1898972709550713602225531927283035966097857533880958941083361893630062289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1898972709550713602225531927283035966097857533880958941083361893630062289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1898972709550713602225531927283035966097857533880958941083361893630062289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5522961947783799418137690084360292652383134700201410552901329 : Int) * 1898972709550713602225531927283035966097857533880958941083361893630062289 = (5522961947783799418137690084360292652383134700201410552901329 : Int) * 1898972709550713602225531927283035966097857533880958941083361893630062289 := rfl
  have hBridge19 : (q11EdgeS002G019082P01LogP2 * (q11EdgeS002G019082P01LogY ^ 2)) = q11EdgeS002G019082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 2 q11EdgeS002G019082P01LogP2 q11EdgeS002G019082P01LogP3 q11EdgeS002G019082P01LogP2_exact hBridge19
theorem q11EdgeS002G019082P01LogP4_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P01LogP4 := by
  have hBridge1 : q11EdgeS002G019082P01LogP4 = N3.frac (976253794037655616852492286416446574499736299223983192029345615842278287764493761) (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081) := rfl
  have hBridge2 : q11EdgeS002G019082P01LogP3 = N3.frac (5522961947783799418137690084360292652383134700201410552901329) (1898972709550713602225531927283035966097857533880958941083361893630062289) := rfl
  have hBridge3 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt4 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge8 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge10 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge9.trans hBridge8
  have hInt11 : (1898972709550713602225531927283035966097857533880958941083361893630062289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5522961947783799418137690084360292652383134700201410552901329 : Int) * (176762723203153204209 : Int) * (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 : Int) = (976253794037655616852492286416446574499736299223983192029345615842278287764493761 : Int) * 1898972709550713602225531927283035966097857533880958941083361893630062289 * 1238339067764482762937329 := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogP3 * (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (976253794037655616852492286416446574499736299223983192029345615842278287764493761) (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (976253794037655616852492286416446574499736299223983192029345615842278287764493761 : Int) * 2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 = (976253794037655616852492286416446574499736299223983192029345615842278287764493761 : Int) * 2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 := rfl
  have hBridge19 : (q11EdgeS002G019082P01LogP3 * (q11EdgeS002G019082P01LogY ^ 2)) = q11EdgeS002G019082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 3 q11EdgeS002G019082P01LogP3 q11EdgeS002G019082P01LogP4 q11EdgeS002G019082P01LogP3_exact hBridge19
theorem q11EdgeS002G019082P01LogP5_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P01LogP5 := by
  have hBridge1 : q11EdgeS002G019082P01LogP5 = N3.frac (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049) (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649) := rfl
  have hBridge2 : q11EdgeS002G019082P01LogP4 = N3.frac (976253794037655616852492286416446574499736299223983192029345615842278287764493761) (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081) := rfl
  have hBridge3 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt4 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge8 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge10 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge9.trans hBridge8
  have hInt11 : (2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (976253794037655616852492286416446574499736299223983192029345615842278287764493761 : Int) * (176762723203153204209 : Int) * (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 : Int) = (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049 : Int) * 2351572094855224575104089834981191427934038636181176893016841111444313714086731108321134873286081 * 1238339067764482762937329 := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogP4 * (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049) (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049 : Int) * 2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 = (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049 : Int) * 2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 := rfl
  have hBridge19 : (q11EdgeS002G019082P01LogP4 * (q11EdgeS002G019082P01LogY ^ 2)) = q11EdgeS002G019082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 4 q11EdgeS002G019082P01LogP4 q11EdgeS002G019082P01LogP5 q11EdgeS002G019082P01LogP4_exact hBridge19
theorem q11EdgeS002G019082P01LogP6_exact : (q11EdgeS002G019082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P01LogP6 := by
  have hBridge1 : q11EdgeS002G019082P01LogP6 = N3.frac (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241) (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521) := rfl
  have hBridge2 : q11EdgeS002G019082P01LogP5 = N3.frac (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049) (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649) := rfl
  have hBridge3 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hInt4 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge8 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge10 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge9.trans hBridge8
  have hInt11 : (2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172565279171506257751034104049517235785553438798257516342238812605114359684874726440898270127939440049 : Int) * (176762723203153204209 : Int) * (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 : Int) = (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241 : Int) * 2912043595723990632731114827539196385716522004081374027016917581630354028504148777246759729918112723562231248678091017649 * 1238339067764482762937329 := rfl
  have hBridge15 : (q11EdgeS002G019082P01LogP5 * (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241) (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241 : Int) * 3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 = (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241 : Int) * 3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 := rfl
  have hBridge19 : (q11EdgeS002G019082P01LogP5 * (q11EdgeS002G019082P01LogY ^ 2)) = q11EdgeS002G019082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01LogY ^ 2) 5 q11EdgeS002G019082P01LogP5 q11EdgeS002G019082P01LogP6 q11EdgeS002G019082P01LogP5_exact hBridge19
def q11EdgeS002G019082P01LogPositive : QI := ⟨((1550520760285 : Rat) / 1099511627776), ((1550520760287 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P01LogPositive_exact : logPos q11EdgeS002G019082P01LogArgument q11EdgeS002G019082P01LogK = q11EdgeS002G019082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P01LogArgument q11EdgeS002G019082P01LogK q11EdgeS002G019082P01LogDown q11EdgeS002G019082P01LogUp q11EdgeS002G019082P01LogY q11EdgeS002G019082P01LogH0 q11EdgeS002G019082P01LogP6 q11EdgeS002G019082P01LogPositive
    q11EdgeS002G019082P01LogDown_exact q11EdgeS002G019082P01LogUp_exact q11EdgeS002G019082P01LogY_exact q11EdgeS002G019082P01LogH0_exact q11EdgeS002G019082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01LogDown = N3.frac (563051028185) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G019082P01LogUp = N3.frac (1126102056371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P01LogY = N3.frac (13295214297) (1112806842073) := rfl
  have hBridge7 : q11EdgeS002G019082P01LogH0 = N3.frac (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108) (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865) := rfl
  have hBridge8 : q11EdgeS002G019082P01LogP6 = N3.frac (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241) (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (563051028185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563051028184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1112806842073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1112806842072 rfl
  have hInt15 : (0 : Int) * 1112806842073 ≤ (13295214297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13295214297 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G019082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13295214297 : Int) * (1121190133276419269158914812474274074925940445494182532917635019419952206425236619161616536735392778151370717359647428044108 : Int) * (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) = (14906463089591984920287895379813042625651812627104804841974214233620021221921501160685468332836019769988653191587130576211303428212076 : Int) * 1112806842073 * 1121136784353736393601479208602590608500860971571329000401513268927686300974097279240002496018473398571459030741065041794865 := rfl
  have hBridge21 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0) = N3.frac (14906463089591984920287895379813042625651812627104804841974214233620021221921501160685468332836019769988653191587130576211303428212076) (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14906463089591984920287895379813042625651812627104804841974214233620021221921501160685468332836019769988653191587130576211303428212076 : Int) * (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) = (29812926179183969840575790759626085251303625254209609683948428467240042443843002321370936665672039539977306383174261152422606856424152 : Int) * 1 * 1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) = N3.frac (29812926179183969840575790759626085251303625254209609683948428467240042443843002321370936665672039539977306383174261152422606856424152) (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4012889806062256901181960613879394917711562827151926433639626545504863967917042648122325032846519163051773133719058864943621243806827232907833722125616807033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13295214297 : Int) * (30503108676667819530524749412675213853782398753401586528135725203210734173712359350432908983034951842852619047659609966241 : Int) * (4012889806062256901181960613879394917711562827151926433639626545504863967917042648122325032846519163051773133719058864943621243806827232907833722125616807033 : Int) = (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * 1112806842073 * 3606097351618378883506019057513537040701511631414570404435348453744574955438392853065619769592258599602983260546883919072541717634884642019919521 := rfl
  have hBridge31 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) = N3.frac (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577) (4012889806062256901181960613879394917711562827151926433639626545504863967917042648122325032846519163051773133719058864943621243806827232907833722125616807033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1112806842073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13295214297 : Int) * (13295214297 : Int) * (1238339067764482762937329 : Int) = (176762723203153204209 : Int) * 1112806842073 * 1112806842073 := rfl
  have hBridge36 : (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) = N3.frac (176762723203153204209) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G019082P01LogY ^ 2) = (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogY) := pow_two q11EdgeS002G019082P01LogY
  have hBridge38 : (q11EdgeS002G019082P01LogY ^ 2) = N3.frac (176762723203153204209) (1238339067764482762937329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1238339067764482762937329 - (176762723203153204209 : Int) * 1) * (1238339067764482762937329 : Int) = (1238162305041279609733120 : Int) * 1 * 1238339067764482762937329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2)) = N3.frac (1238162305041279609733120) (1238339067764482762937329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4012889806062256901181960613879394917711562827151926433639626545504863967917042648122325032846519163051773133719058864943621243806827232907833722125616807033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1238339067764482762937329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4012316999027012299022700857674707189951163911303161899635552597288835121412527327923323162967625814449090926961012560801632257304886759026455467679536906240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1238162305041279609733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * 1238339067764482762937329 * (4012316999027012299022700857674707189951163911303161899635552597288835121412527327923323162967625814449090926961012560801632257304886759026455467679536906240 : Int) = (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * 4012889806062256901181960613879394917711562827151926433639626545504863967917042648122325032846519163051773133719058864943621243806827232907833722125616807033 * (1238162305041279609733120 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))) = N3.frac (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577) (4012316999027012299022700857674707189951163911303161899635552597288835121412527327923323162967625814449090926961012560801632257304886759026455467679536906240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4012316999027012299022700857674707189951163911303161899635552597288835121412527327923323162967625814449090926961012560801632257304886759026455467679536906240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * (2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 : Int) = (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * 1 * 4012316999027012299022700857674707189951163911303161899635552597288835121412527327923323162967625814449090926961012560801632257304886759026455467679536906240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2)))) = N3.frac (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577) (2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G019082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G019082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G019082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G019082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1126102056371 : Int) * 549755813888 - (563051028185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G019082P01LogUp - q11EdgeS002G019082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126102056370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (563051028185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1126102056370 : Int) = (1 : Int) * 1099511627776 * (563051028185 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G019082P01LogUp - q11EdgeS002G019082P01LogDown) / q11EdgeS002G019082P01LogDown) = N3.frac (1) (1126102056370) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((29812926179183969840575790759626085251303625254209609683948428467240042443843002321370936665672039539977306383174261152422606856424152 : Int) * 2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 - (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * 1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145) * (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 : Int) = (738264827960878661490730439975483604923868100587063668168212200966436362938938792198173300097416797256271495687683283772744881756725215342976079216094413599 : Int) * 1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 * 2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) = N3.frac (738264827960878661490730439975483604923868100587063668168212200966436362938938792198173300097416797256271495687683283772744881756725215342976079216094413599) (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G019082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((738264827960878661490730439975483604923868100587063668168212200966436362938938792198173300097416797256271495687683283772744881756725215342976079216094413599 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048) * (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 : Int) = (20774654648275814274945338285458931367013038450294235226161243706052188717873437284367665283227989876220101652982391013189210621615181748816910764866756136699895927010987691 : Int) * 30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogK : Rat) * L2.lo)) = N3.frac (20774654648275814274945338285458931367013038450294235226161243706052188717873437284367665283227989876220101652982391013189210621615181748816910764866756136699895927010987691) (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154474204462539973512373983020476226813119810585171733135968774995620152174382302125047941774253593856290000687998983590862841906238140222518535505662170890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((29812926179183969840575790759626085251303625254209609683948428467240042443843002321370936665672039539977306383174261152422606856424152 : Int) * 2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 + (405545366580978744542048476303741856246340215433179750591352686478190583290207041601477244650546022191800638026338570812611030547577 : Int) * 1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145) * (154474204462539973512373983020476226813119810585171733135968774995620152174382302125047941774253593856290000687998983590862841906238140222518535505662170890240 : Int) = (3691324139804393307453714653863871495345999978400669117086922941225358524376285029304584141836910678165764105934092602951141946081882132854785538179176394853 : Int) * 1247608684528559392321953841386616070292690566475905253604531729845825787585367817082968439050955138534661193427062018120439480517355145 * 2006158499513506149511350428837353594975581955651580949817776298644417560706263663961661581483812907224545463480506280400816128652443379513227733839768453120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) = N3.frac (3691324139804393307453714653863871495345999978400669117086922941225358524376285029304584141836910678165764105934092602951141946081882132854785538179176394853) (154474204462539973512373983020476226813119810585171733135968774995620152174382302125047941774253593856290000687998983590862841906238140222518535505662170890240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (154474204462539973512373983020476226813119810585171733135968774995620152174382302125047941774253593856290000687998983590862841906238140222518535505662170890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126102056370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3691324139804393307453714653863871495345999978400669117086922941225358524376285029304584141836910678165764105934092602951141946081882132854785538179176394853 : Int) * 1126102056370 + (1 : Int) * 154474204462539973512373983020476226813119810585171733135968774995620152174382302125047941774253593856290000687998983590862841906238140222518535505662170890240) * (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 : Int) = (738264827988313866601812338865018396357274682727891356247396630670549080348317505725454927989793704602491811766374458833861344245834586995759767517780049121 : Int) * 154474204462539973512373983020476226813119810585171733135968774995620152174382302125047941774253593856290000687998983590862841906238140222518535505662170890240 * 1126102056370 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogUp - q11EdgeS002G019082P01LogDown) / q11EdgeS002G019082P01LogDown)) = N3.frac (738264827988313866601812338865018396357274682727891356247396630670549080348317505725454927989793704602491811766374458833861344245834586995759767517780049121) (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G019082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((738264827988313866601812338865018396357274682727891356247396630670549080348317505725454927989793704602491811766374458833861344245834586995759767517780049121 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048) * (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 : Int) = (20774654648288896400214690044737491424099199193697201810750454385076971571316471563011049114615571619554032380363330788943963955071368503562932429039968613244756487524610389 : Int) * 30894840892507994702474796604095245362623962117034346627193754999124030434876460425009588354850718771258000137599796718172568381247628044503707101132434178048 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogUp - q11EdgeS002G019082P01LogDown) / q11EdgeS002G019082P01LogDown)) + ((q11EdgeS002G019082P01LogK : Rat) * L2.hi)) = N3.frac (20774654648288896400214690044737491424099199193697201810750454385076971571316471563011049114615571619554032380363330788943963955071368503562932429039968613244756487524610389) (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550520760285 : Int) * 14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 ≤ (20774654648275814274945338285458931367013038450294235226161243706052188717873437284367665283227989876220101652982391013189210621615181748816910764866756136699895927010987691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9514997657950820667319863903582017760182203942337959955162583418096845672479946005783456659989278900329227167095768820940824914177307748314959465655903517643562368909705216 rfl
  have hInt114 : (20774654648275814274945338285458931367013038450294235226161243706052188717873437284367665283227989876220101652982391013189210621615181748816910764866756136699895927010987691 : Int) * 1099511627776 < ((1550520760285 : Int)+1) * 14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5216810476370389575177960099683003260050932290531353583957973889682480973789118146461868597717705987393741953692708465480268254676274655108210195452320482356437631090294783 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogK : Rat) * L2.lo))) = N3.frac (1550520760285) 1099511627776 := root129_rdn_cert (1550520760285 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550520760287 : Int)-1) * 14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 < (20774654648288896400214690044737491424099199193697201810750454385076971571316471563011049114615571619554032380363330788943963955071368503562932429039968613244756487524610389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9167138373304105713520919684497079201335110638486876397583281544402184825963791315257654767632305207647044123040548172293750433972898780141061105499534694920605669590564863 rfl
  have hInt118 : (20774654648288896400214690044737491424099199193697201810750454385076971571316471563011049114615571619554032380363330788943963955071368503562932429039968613244756487524610389 : Int) * 1099511627776 ≤ (1550520760287 : Int) * 14731808134321210242497824003265021020233136232869313539120557307779326646269064152245325257706984887722969120788477286421093168853582403423169661108224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5564669761017104528976904318767941818898025594382437141537275763377141820305272836987670490074679680075924997747929114127342734880683623282108555608689305079394330409435136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogUp - q11EdgeS002G019082P01LogDown) / q11EdgeS002G019082P01LogDown)) + ((q11EdgeS002G019082P01LogK : Rat) * L2.hi))) = N3.frac (1550520760287) 1099511627776 := root129_rup_cert (1550520760287 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G019082P01LogPositive.lo = N3.frac (1550520760285) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G019082P01LogPositive.hi = N3.frac (1550520760287) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550520760285 : Int) * 1099511627776 = (1550520760285 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogK : Rat) * L2.lo))) = q11EdgeS002G019082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550520760287 : Int) * 1099511627776 = (1550520760287 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P01LogY * q11EdgeS002G019082P01LogP6) / ((1 : Rat) - (q11EdgeS002G019082P01LogY ^ 2))))) + ((q11EdgeS002G019082P01LogUp - q11EdgeS002G019082P01LogDown) / q11EdgeS002G019082P01LogDown)) + ((q11EdgeS002G019082P01LogK : Rat) * L2.hi))) = q11EdgeS002G019082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G019082P01LogValue : QI := ⟨((1550520760285 : Rat) / 1099511627776), ((1550520760287 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P01LogValue_exact : logI q11EdgeS002G019082P01LogArgument = q11EdgeS002G019082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P01LogArgument q11EdgeS002G019082P01LogK q11EdgeS002G019082P01LogPositive q11EdgeS002G019082P01LogValue q11EdgeS002G019082P01LogK_exact q11EdgeS002G019082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01LogArgument = N3.frac (1619054937031593898455929510112581480952929) (395206127012035022258125762820349006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395206127012035022258125762820349006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395206127012035022258125762820349006249999 rfl
  have hInt7 : (0 : Int) * 395206127012035022258125762820349006250000 < (1619054937031593898455929510112581480952929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619054937031593898455929510112581480952928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P01LogPositive.lo = N3.frac (1550520760285) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082P01LogPositive.hi = N3.frac (1550520760287) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P01LogValue.lo = N3.frac (1550520760285) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082P01LogValue.hi = N3.frac (1550520760287) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1550520760285 : Int) * 1099511627776 = (1550520760285 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082P01LogPositive.lo = q11EdgeS002G019082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1550520760287 : Int) * 1099511627776 = (1550520760287 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P01LogPositive.hi = q11EdgeS002G019082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P01AtanMagnitude : Rat := ((1267705804203950969423 : Rat) / 109439165837500000000)
def q11EdgeS002G019082P01AtanReduced : Rat := ((109439165837500000000 : Rat) / 1267705804203950969423)
def q11EdgeS002G019082P01AtanRatio : Rat := ((109439165837500000000 : Rat) / 1267705804203950969423)
def q11EdgeS002G019082P01AtanDown : Rat := ((47459605759 : Rat) / 549755813888)
def q11EdgeS002G019082P01AtanUp : Rat := ((94919211519 : Rat) / 1099511627776)
def q11EdgeS002G019082P01AtanIndex : Nat := 0
theorem q11EdgeS002G019082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P01AtanArgument = q11EdgeS002G019082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P01AtanArgument = N3.frac (1267705804203950969423) (109439165837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt5 : (0 : Int) * 109439165837500000000 ≤ (1267705804203950969423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267705804203950969423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P01AtanMagnitude = N3.frac (1267705804203950969423) (109439165837500000000) := rfl
  have hInt8 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1267705804203950969423 : Int) * 109439165837500000000 = (1267705804203950969423 : Int) * 109439165837500000000 := rfl
  have hBridge11 : q11EdgeS002G019082P01AtanArgument = q11EdgeS002G019082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P01AtanMagnitude = q11EdgeS002G019082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P01AtanMagnitude = N3.frac (1267705804203950969423) (109439165837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt5 : (1 : Int) * 109439165837500000000 < (1267705804203950969423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158266638366450969422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 109439165837500000000 * (1267705804203950969423 : Int) = (109439165837500000000 : Int) * 1 * (1267705804203950969423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P01AtanMagnitude) = N3.frac (109439165837500000000) (1267705804203950969423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P01AtanReduced = N3.frac (109439165837500000000) (1267705804203950969423) := rfl
  have hInt14 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (109439165837500000000 : Int) * 1267705804203950969423 = (109439165837500000000 : Int) * 1267705804203950969423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P01AtanMagnitude) = q11EdgeS002G019082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P01AtanIndex_exact : atIdx q11EdgeS002G019082P01AtanReduced = q11EdgeS002G019082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P01AtanReduced = N3.frac (109439165837500000000) (1267705804203950969423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1267705804203950969423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267705804203950969422 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (109439165837500000000 : Int) * 8 < (1 : Int) * 1267705804203950969423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392192477503950969422 rfl
  have hBridge13 : q11EdgeS002G019082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082P01AtanIndex]
theorem q11EdgeS002G019082P01AtanRatio_exact : (q11EdgeS002G019082P01AtanReduced - (q11EdgeS002G019082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P01AtanReduced * ((q11EdgeS002G019082P01AtanIndex : Rat) / 4)) = q11EdgeS002G019082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P01AtanReduced = N3.frac (109439165837500000000) (1267705804203950969423) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((109439165837500000000 : Int) * 1 - (0 : Int) * 1267705804203950969423) * (1267705804203950969423 : Int) = (109439165837500000000 : Int) * 1267705804203950969423 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082P01AtanReduced - ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (109439165837500000000) (1267705804203950969423) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109439165837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1267705804203950969423 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082P01AtanReduced * ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P01AtanReduced * ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (109439165837500000000 : Int) * 1 * (1267705804203950969423 : Int) = (109439165837500000000 : Int) * 1267705804203950969423 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P01AtanReduced - ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P01AtanReduced * ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (109439165837500000000) (1267705804203950969423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P01AtanRatio = N3.frac (109439165837500000000) (1267705804203950969423) := rfl
  have hInt35 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1267705804203950969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (109439165837500000000 : Int) * 1267705804203950969423 = (109439165837500000000 : Int) * 1267705804203950969423 := rfl
  have hBridge38 : ((q11EdgeS002G019082P01AtanReduced - ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P01AtanReduced * ((q11EdgeS002G019082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P01AtanDown_exact : rdn q11EdgeS002G019082P01AtanRatio = q11EdgeS002G019082P01AtanDown := by
  have hBridge1 : q11EdgeS002G019082P01AtanRatio = N3.frac (109439165837500000000) (1267705804203950969423) := rfl
  have hInt2 : 0 < (1267705804203950969423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94919211518 : Int) * 1267705804203950969423 ≤ (109439165837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606119624437112585886 rfl
  have hInt4 : (109439165837500000000 : Int) * 1099511627776 < ((94919211518 : Int)+1) * 1267705804203950969423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661586179766838383536 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P01AtanRatio) = N3.frac (94919211518) 1099511627776 := root129_rdn_cert (94919211518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94919211518 : Int) * 549755813888 = (47459605759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P01AtanRatio) = q11EdgeS002G019082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P01AtanUp_exact : rup q11EdgeS002G019082P01AtanRatio = q11EdgeS002G019082P01AtanUp := by
  have hBridge1 : q11EdgeS002G019082P01AtanRatio = N3.frac (109439165837500000000) (1267705804203950969423) := rfl
  have hInt2 : 0 < (1267705804203950969423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94919211519 : Int)-1) * 1267705804203950969423 < (109439165837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606119624437112585885 rfl
  have hInt4 : (109439165837500000000 : Int) * 1099511627776 ≤ (94919211519 : Int) * 1267705804203950969423 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661586179766838383537 rfl
  have hBridge5 : (rup q11EdgeS002G019082P01AtanRatio) = N3.frac (94919211519) 1099511627776 := root129_rup_cert (94919211519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P01AtanUp = N3.frac (94919211519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94919211519 : Int) * 1099511627776 = (94919211519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P01AtanRatio) = q11EdgeS002G019082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P01AtanH0 : Rat := ((8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G019082P01AtanH1 : Rat := ((9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G019082P01AtanH2 : Rat := ((19030384233340453814525569008775853133782977104614432104835711073074616517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G019082P01AtanH3 : Rat := ((8990943221370403713508063056047913300996603606079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G019082P01AtanH4 : Rat := ((3304274276331032876747255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G019082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P01AtanP1 : Rat := ((2252414178799705966081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G019082P01AtanP2 : Rat := ((5073369632857953797103592625021545522498561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G019082P01AtanP3 : Rat := ((11427329695341113756195745585692357490176898616507289645437309441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G019082P01AtanP4 : Rat := ((25739079431605248904504997481731417380067140089829937213437943194964985998236247070721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G019082P01AtanP5 : Rat := ((57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G019082P01AtanP6 : Rat := ((130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G019082P01AtanH6_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 6 0 = q11EdgeS002G019082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P01AtanH5_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 5 1 = q11EdgeS002G019082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2252414178799705966081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH6)) = q11EdgeS002G019082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P01AtanDown ^ 2) 5 0 q11EdgeS002G019082P01AtanH6 q11EdgeS002G019082P01AtanH5 q11EdgeS002G019082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06ef1f30d05d8f70 : q11EdgeS002G019082P01AtanH4 = N3.frac (3304274276331032876747255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanH4_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 4 2 = q11EdgeS002G019082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH4 = N3.frac (3304274276331032876747255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06ef1f30d05d8f70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2252414178799705966081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2252414178799705966081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH5) = N3.frac (-2252414178799705966081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2252414178799705966081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304274276331032876747255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH5)) = N3.frac (3304274276331032876747255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304274276331032876747255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304274276331032876747255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH5)) = q11EdgeS002G019082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P01AtanDown ^ 2) 4 1 q11EdgeS002G019082P01AtanH5 q11EdgeS002G019082P01AtanH4 q11EdgeS002G019082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_061a7671b588b630 : q11EdgeS002G019082P01AtanH3 = N3.frac (8990943221370403713508063056047913300996603606079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanH3_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 3 3 = q11EdgeS002G019082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH3 = N3.frac (8990943221370403713508063056047913300996603606079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_061a7671b588b630
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P01AtanH4 = N3.frac (3304274276331032876747255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06ef1f30d05d8f70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2252414178799705966081 : Int) * (3304274276331032876747255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7442594230651156125319549483441126160639857655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH4) = N3.frac (-7442594230651156125319549483441126160639857655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7442594230651156125319549483441126160639857655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8990943221370403713508063056047913300996603606079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH4)) = N3.frac (8990943221370403713508063056047913300996603606079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8990943221370403713508063056047913300996603606079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8990943221370403713508063056047913300996603606079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH4)) = q11EdgeS002G019082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P01AtanDown ^ 2) 3 2 q11EdgeS002G019082P01AtanH4 q11EdgeS002G019082P01AtanH3 q11EdgeS002G019082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03d86081d449c1e9 : q11EdgeS002G019082P01AtanH2 = N3.frac (19030384233340453814525569008775853133782977104614432104835711073074616517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanH2_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 2 4 = q11EdgeS002G019082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH2 = N3.frac (19030384233340453814525569008775853133782977104614432104835711073074616517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_03d86081d449c1e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P01AtanH3 = N3.frac (8990943221370403713508063056047913300996603606079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_061a7671b588b630
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2252414178799705966081 : Int) * (8990943221370403713508063056047913300996603606079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20251327992597800848714848291212284082299393248375885214961215059406399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH3) = N3.frac (-20251327992597800848714848291212284082299393248375885214961215059406399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20251327992597800848714848291212284082299393248375885214961215059406399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19030384233340453814525569008775853133782977104614432104835711073074616517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH3)) = N3.frac (19030384233340453814525569008775853133782977104614432104835711073074616517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19030384233340453814525569008775853133782977104614432104835711073074616517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19030384233340453814525569008775853133782977104614432104835711073074616517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH3)) = q11EdgeS002G019082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P01AtanDown ^ 2) 2 3 q11EdgeS002G019082P01AtanH3 q11EdgeS002G019082P01AtanH2 q11EdgeS002G019082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfa7200c54411d2a : q11EdgeS002G019082P01AtanH1 = N3.frac (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanH1_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 1 5 = q11EdgeS002G019082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH1 = N3.frac (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bfa7200c54411d2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P01AtanH2 = N3.frac (19030384233340453814525569008775853133782977104614432104835711073074616517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_03d86081d449c1e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2252414178799705966081 : Int) * (19030384233340453814525569008775853133782977104614432104835711073074616517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-42864307275182410281007732126408269777417835603019823139988326611117684890285503414726084359877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH2) = N3.frac (-42864307275182410281007732126408269777417835603019823139988326611117684890285503414726084359877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-42864307275182410281007732126408269777417835603019823139988326611117684890285503414726084359877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH2)) = N3.frac (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH2)) = q11EdgeS002G019082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P01AtanDown ^ 2) 1 4 q11EdgeS002G019082P01AtanH2 q11EdgeS002G019082P01AtanH1 q11EdgeS002G019082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b900208ae547affd : q11EdgeS002G019082P01AtanH0 = N3.frac (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanH0_exact : hsum (-q11EdgeS002G019082P01AtanDown ^ 2) 0 6 = q11EdgeS002G019082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge8 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (-2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P01AtanH0 = N3.frac (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b900208ae547affd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P01AtanH1 = N3.frac (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bfa7200c54411d2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2252414178799705966081 : Int) * (9594108452446111125524656606255750684777752958623284666269515802430537718534088853134184893811003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-21609905911231725248744579373740994105718153472516603973787645646370126826492764203207810976720094264832138551942589243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH1) = N3.frac (-21609905911231725248744579373740994105718153472516603973787645646370126826492764203207810976720094264832138551942589243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-21609905911231725248744579373740994105718153472516603973787645646370126826492764203207810976720094264832138551942589243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH1)) = N3.frac (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P01AtanDown ^ 2)) * q11EdgeS002G019082P01AtanH1)) = q11EdgeS002G019082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P01AtanDown ^ 2) 0 5 q11EdgeS002G019082P01AtanH1 q11EdgeS002G019082P01AtanH0 q11EdgeS002G019082P01AtanH1_exact hBridge33
theorem q11EdgeS002G019082P01AtanP0_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f447f01d823f5c69 : q11EdgeS002G019082P01AtanP1 = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanP1_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP1 = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f447f01d823f5c69
  have hBridge2 : q11EdgeS002G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge10 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2252414178799705966081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01AtanP0 * (q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2252414178799705966081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2252414178799705966081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P01AtanP0 * (q11EdgeS002G019082P01AtanDown ^ 2)) = q11EdgeS002G019082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01AtanDown ^ 2) 0 q11EdgeS002G019082P01AtanP0 q11EdgeS002G019082P01AtanP1 q11EdgeS002G019082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2bfa996782f479d9 : q11EdgeS002G019082P01AtanP2 = N3.frac (5073369632857953797103592625021545522498561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanP2_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP2 = N3.frac (5073369632857953797103592625021545522498561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bfa996782f479d9
  have hBridge2 : q11EdgeS002G019082P01AtanP1 = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f447f01d823f5c69
  have hBridge3 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge10 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2252414178799705966081 : Int) * (2252414178799705966081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5073369632857953797103592625021545522498561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01AtanP1 * (q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (5073369632857953797103592625021545522498561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5073369632857953797103592625021545522498561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5073369632857953797103592625021545522498561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P01AtanP1 * (q11EdgeS002G019082P01AtanDown ^ 2)) = q11EdgeS002G019082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01AtanDown ^ 2) 1 q11EdgeS002G019082P01AtanP1 q11EdgeS002G019082P01AtanP2 q11EdgeS002G019082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49d2b90e983755fc : q11EdgeS002G019082P01AtanP3 = N3.frac (11427329695341113756195745585692357490176898616507289645437309441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanP3_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP3 = N3.frac (11427329695341113756195745585692357490176898616507289645437309441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_49d2b90e983755fc
  have hBridge2 : q11EdgeS002G019082P01AtanP2 = N3.frac (5073369632857953797103592625021545522498561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bfa996782f479d9
  have hBridge3 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge10 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5073369632857953797103592625021545522498561 : Int) * (2252414178799705966081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11427329695341113756195745585692357490176898616507289645437309441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01AtanP2 * (q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (11427329695341113756195745585692357490176898616507289645437309441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11427329695341113756195745585692357490176898616507289645437309441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11427329695341113756195745585692357490176898616507289645437309441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P01AtanP2 * (q11EdgeS002G019082P01AtanDown ^ 2)) = q11EdgeS002G019082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01AtanDown ^ 2) 2 q11EdgeS002G019082P01AtanP2 q11EdgeS002G019082P01AtanP3 q11EdgeS002G019082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6827b7c442bf387b : q11EdgeS002G019082P01AtanP4 = N3.frac (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanP4_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP4 = N3.frac (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6827b7c442bf387b
  have hBridge2 : q11EdgeS002G019082P01AtanP3 = N3.frac (11427329695341113756195745585692357490176898616507289645437309441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_49d2b90e983755fc
  have hBridge3 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge10 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11427329695341113756195745585692357490176898616507289645437309441 : Int) * (2252414178799705966081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01AtanP3 * (q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P01AtanP3 * (q11EdgeS002G019082P01AtanDown ^ 2)) = q11EdgeS002G019082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01AtanDown ^ 2) 3 q11EdgeS002G019082P01AtanP3 q11EdgeS002G019082P01AtanP4 q11EdgeS002G019082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_934c7b260ccfb1d5 : q11EdgeS002G019082P01AtanP5 = N3.frac (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanP5_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP5 = N3.frac (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_934c7b260ccfb1d5
  have hBridge2 : q11EdgeS002G019082P01AtanP4 = N3.frac (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6827b7c442bf387b
  have hBridge3 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge10 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25739079431605248904504997481731417380067140089829937213437943194964985998236247070721 : Int) * (2252414178799705966081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01AtanP4 * (q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P01AtanP4 * (q11EdgeS002G019082P01AtanDown ^ 2)) = q11EdgeS002G019082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01AtanDown ^ 2) 4 q11EdgeS002G019082P01AtanP4 q11EdgeS002G019082P01AtanP5 q11EdgeS002G019082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f1e27d03dea561ff : q11EdgeS002G019082P01AtanP6 = N3.frac (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanP6_exact : (q11EdgeS002G019082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P01AtanP6 = N3.frac (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f1e27d03dea561ff
  have hBridge2 : q11EdgeS002G019082P01AtanP5 = N3.frac (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_934c7b260ccfb1d5
  have hBridge3 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47459605759 : Int) * (47459605759 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2252414178799705966081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P01AtanDown ^ 2) = (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanDown) := pow_two q11EdgeS002G019082P01AtanDown
  have hBridge10 : (q11EdgeS002G019082P01AtanDown ^ 2) = N3.frac (2252414178799705966081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57975067460999539314613496339513776419119336214741170406577650437765716134069879758291105208100743634214401 : Int) * (2252414178799705966081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P01AtanP5 * (q11EdgeS002G019082P01AtanDown ^ 2)) = N3.frac (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P01AtanP5 * (q11EdgeS002G019082P01AtanDown ^ 2)) = q11EdgeS002G019082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P01AtanDown ^ 2) 5 q11EdgeS002G019082P01AtanP5 q11EdgeS002G019082P01AtanP6 q11EdgeS002G019082P01AtanP5_exact hBridge19
def q11EdgeS002G019082P01AtanSeries : QI := ⟨((1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Rat) / (45045 * 2 ^ 507)), ((1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G019082P01AtanShifted : QI := ⟨((1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Rat) / (45045 * 2 ^ 507)), ((1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G019082P01AtanPositive : QI := ⟨((534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G019082P01AtanValue : QI := ⟨((816212182289 : Rat) / 549755813888), ((408106091145 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_67f89ede541c94c7 : q11EdgeS002G019082P01AtanSeries.lo = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b47902aad763a909 : q11EdgeS002G019082P01AtanSeries.hi = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanSeries_exact : atser q11EdgeS002G019082P01AtanRatio = q11EdgeS002G019082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P01AtanRatio q11EdgeS002G019082P01AtanDown q11EdgeS002G019082P01AtanUp q11EdgeS002G019082P01AtanH0 q11EdgeS002G019082P01AtanP6 q11EdgeS002G019082P01AtanSeries
    q11EdgeS002G019082P01AtanDown_exact q11EdgeS002G019082P01AtanUp_exact q11EdgeS002G019082P01AtanH0_exact q11EdgeS002G019082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01AtanDown = N3.frac (47459605759) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G019082P01AtanUp = N3.frac (94919211519) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P01AtanH0 = N3.frac (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b900208ae547affd
  have hBridge7 : q11EdgeS002G019082P01AtanP6 = N3.frac (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f1e27d03dea561ff
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47459605759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47459605759 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47459605759 : Int) * (8716178988201207984866255353234106803308764827145900849110425899679161133220728660984019873706558798240445684578496926917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (413666418504908843529315317407113994517533735445590235471684159055355871970491460177013548205134250617044375078548330240273855315003 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanH0) = N3.frac (413666418504908843529315317407113994517533735445590235471684159055355871970491460177013548205134250617044375078548330240273855315003) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47459605759 : Int) * (130583863966024831736213626122760858324058484909092330350926561657308233162978890598467260132483450474121178439351316437187732481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) = N3.frac (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) / (13 : Rat)) = N3.frac (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((413666418504908843529315317407113994517533735445590235471684159055355871970491460177013548205134250617044375078548330240273855315003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanH0) - ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) / (13 : Rat))) = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((413666418504908843529315317407113994517533735445590235471684159055355871970491460177013548205134250617044375078548330240273855315003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6197458702314424684605010179190054072696269158644372952985564736617254407059827741842447735556562669093792760724104369806586270219418958079 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1625299045623830642122797860092845627555631808452527651690695270942548339400537964702907622760264073842733080526282947962786795652733252665298719969150808951 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanH0) + ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) / (13 : Rat))) = N3.frac (1625299045623830642122797860092845627555631808452527651690695270942548339400537964702907622760264073842733080526282947962786795652733252665298719969150808951) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94919211519 : Int) * 549755813888 - (47459605759 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G019082P01AtanUp - q11EdgeS002G019082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1625299045623830642122797860092845627555631808452527651690695270942548339400537964702907622760264073842733080526282947962786795652733252665298719969150808951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanH0) + ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P01AtanUp - q11EdgeS002G019082P01AtanDown)) = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082P01AtanSeries.lo = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67f89ede541c94c7
  have hBridge52 : q11EdgeS002G019082P01AtanSeries.hi = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b47902aad763a909
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanH0) - ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) / (13 : Rat))) = q11EdgeS002G019082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanH0) + ((q11EdgeS002G019082P01AtanDown * q11EdgeS002G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P01AtanUp - q11EdgeS002G019082P01AtanDown)) = q11EdgeS002G019082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a6b45df45783153 : q11EdgeS002G019082P01AtanShifted.lo = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9700855f9a48be50 : q11EdgeS002G019082P01AtanShifted.hi = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanShifted_exact : atanS q11EdgeS002G019082P01AtanReduced = q11EdgeS002G019082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P01AtanReduced q11EdgeS002G019082P01AtanRatio q11EdgeS002G019082P01AtanIndex q11EdgeS002G019082P01AtanSeries q11EdgeS002G019082P01AtanShifted
    q11EdgeS002G019082P01AtanIndex_exact q11EdgeS002G019082P01AtanRatio_exact q11EdgeS002G019082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01AtanSeries.lo = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67f89ede541c94c7
  have hBridge5 : q11EdgeS002G019082P01AtanSeries.hi = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b47902aad763a909
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082P01AtanSeries.lo) = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082P01AtanSeries.hi) = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082P01AtanShifted.lo = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a6b45df45783153
  have hBridge17 : q11EdgeS002G019082P01AtanShifted.hi = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9700855f9a48be50
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082P01AtanSeries.lo) = q11EdgeS002G019082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082P01AtanSeries.hi) = q11EdgeS002G019082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a54982ab0de30be2 : q11EdgeS002G019082P01AtanPositive.lo = N3.frac (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f90944a258cc3877 : q11EdgeS002G019082P01AtanPositive.hi = N3.frac (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P01AtanPositive_exact : atanP q11EdgeS002G019082P01AtanMagnitude = q11EdgeS002G019082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P01AtanMagnitude q11EdgeS002G019082P01AtanReduced q11EdgeS002G019082P01AtanShifted q11EdgeS002G019082P01AtanPositive
    q11EdgeS002G019082P01AtanReduced_exact q11EdgeS002G019082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01AtanMagnitude = N3.frac (1267705804203950969423) (109439165837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt7 : (1 : Int) * 109439165837500000000 < (1267705804203950969423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158266638366450969422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P01AtanShifted.lo = N3.frac (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a6b45df45783153
  have hBridge24 : q11EdgeS002G019082P01AtanShifted.hi = N3.frac (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9700855f9a48be50
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1625299045640996067348503898918844656756807733286810562254213779913550625197208481057294383302051084146992723573267128152284325111757355944653400244006990711 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P01AtanShifted.hi) = N3.frac (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1625299045623787693733990821129781314835090021377803866545425865437984149436913207129866698154013105679925673546986127978954977609450493022446099395771321481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P01AtanShifted.lo) = N3.frac (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P01AtanPositive.lo = N3.frac (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a54982ab0de30be2
  have hBridge46 : q11EdgeS002G019082P01AtanPositive.hi = N3.frac (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f90944a258cc3877
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P01AtanShifted.hi) = q11EdgeS002G019082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P01AtanShifted.lo) = q11EdgeS002G019082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P01AtanValue_exact : atanI q11EdgeS002G019082P01AtanArgument = q11EdgeS002G019082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P01AtanArgument q11EdgeS002G019082P01AtanMagnitude q11EdgeS002G019082P01AtanPositive q11EdgeS002G019082P01AtanValue
    q11EdgeS002G019082P01AtanMagnitude_exact q11EdgeS002G019082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01AtanArgument = N3.frac (1267705804203950969423) (109439165837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt7 : (0 : Int) * 109439165837500000000 ≤ (1267705804203950969423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267705804203950969423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P01AtanPositive.lo = N3.frac (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a54982ab0de30be2
  have hBridge10 : q11EdgeS002G019082P01AtanPositive.hi = N3.frac (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f90944a258cc3877
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1632424364578 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85717754955087897677305534052481978543888492905073555526955341127247336554478535094692280872887252842702206550434106885060744529555551375252584140074065742201263275114496 rfl
  have hInt13 : (534463088355797576961839598555543238985307050105019673001139594997928606646713440595278191180301756396407196306304642347198659337553019069222248609325793033459867425101221 : Int) * 1099511627776 < ((1632424364578 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274267303474310809682909626820562952636772251635966125728598515503344330581870501342604841463099936509987467977217122115452417875496713102499328763401134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P01AtanPositive.lo) = N3.frac (1632424364578) 1099511627776 := root129_rdn_cert (1632424364578 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1632424364580 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86618449928961279275721243070280694582776535374964762261746572096714294214339619548520052672874518144174463523057554634553237636637964458754285018367807210190240871350271 rfl
  have hInt17 : (534463088356125800642505206025978946776901630851496994361693547113798754007769791000398993242104221077553548442228524372707555775039352281069893859526936108434991735712347 : Int) * 1099511627776 ≤ (1632424364580 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273366608500437428084493917802764236597884209166074918993807284533877372922009416888777069663112671208515211004593674365959924768414300018997627885107392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G019082P01AtanPositive.hi) = N3.frac (1632424364580) 1099511627776 := root129_rup_cert (1632424364580 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P01AtanValue.lo = N3.frac (816212182289) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082P01AtanValue.hi = N3.frac (408106091145) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632424364578 : Int) * 549755813888 = (816212182289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P01AtanPositive.lo) = q11EdgeS002G019082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632424364580 : Int) * 274877906944 = (408106091145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P01AtanPositive.hi) = q11EdgeS002G019082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P01 : EV := ⟨⟨((-369684988799 : Rat) / 1099511627776), ((-92421247199 : Rat) / 274877906944)⟩, ⟨((1550520760285 : Rat) / 2199023255552), ((1550520760287 : Rat) / 2199023255552)⟩, ⟨((816212182289 : Rat) / 549755813888), ((408106091145 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G019082P01AtU_exact : edge q11EdgeS002G019082P01U q11EdgeS002G019082Y = q11EdgeS002G019082P01 := by
  refine q11Edge082_exact q11EdgeS002G019082P01U q11EdgeS002G019082Y q11EdgeS002G019082P01LogArgument q11EdgeS002G019082P01AtanArgument q11EdgeS002G019082P01LogValue q11EdgeS002G019082P01AtanValue q11EdgeS002G019082P01
    q11EdgeS002G019082P01LogArgument_exact q11EdgeS002G019082P01AtanArgument_exact q11EdgeS002G019082P01LogValue_exact q11EdgeS002G019082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P01U = N3.frac (1267705804203950969423) (628654218956681322500) := rfl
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
  have hInt17 : 0 < (628654218956681322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628654218956681322499 rfl
  have hInt18 : (0 : Int) * 628654218956681322500 ≤ (1267705804203950969423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267705804203950969423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P01LogValue.lo = N3.frac (1550520760285) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082P01LogValue.hi = N3.frac (1550520760287) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1550520760285 : Int) * (2199023255552 : Int) = (1550520760285 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) = N3.frac (1550520760285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1550520760287 : Int) * (2199023255552 : Int) = (1550520760287 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) = N3.frac (1550520760287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P01AtanValue.lo = N3.frac (816212182289) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082P01AtanValue.hi = N3.frac (408106091145) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1550520760285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-648502495267 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) - (1 : Rat)) = N3.frac (-648502495267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1267705804203950969423 : Int) * (-648502495267 : Int) * (1382425247186621194665742827520000 : Int) = (-822110377290721142250939119220941 : Int) * 628654218956681322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) - (1 : Rat))) = N3.frac (-822110377290721142250939119220941) (1382425247186621194665742827520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (816212182289 : Int) * (2160039448729095616665223168 : Int) = (558284877350710320950234375 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.lo) = N3.frac (558284877350710320950234375) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-822110377290721142250939119220941 : Int) * 2160039448729095616665223168 + (558284877350710320950234375 : Int) * 1382425247186621194665742827520000) * (1382425247186621194665742827520000 : Int) = (-464808055786266536842789119220941 : Int) * 1382425247186621194665742827520000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.lo)) = N3.frac (-464808055786266536842789119220941) (1382425247186621194665742827520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1550520760287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-648502495265 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) - (1 : Rat)) = N3.frac (-648502495265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276485049437324238933148565504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1267705804203950969423 : Int) * (-648502495265 : Int) * (276485049437324238933148565504000 : Int) = (-164422075457637146128506243456419 : Int) * 628654218956681322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) - (1 : Rat))) = N3.frac (-164422075457637146128506243456419) (276485049437324238933148565504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (408106091145 : Int) * (1080019724364547808332611584 : Int) = (279142438675697157868359375 : Int) * 251461687582672529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.hi) = N3.frac (279142438675697157868359375) (1080019724364547808332611584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276485049437324238933148565504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276485049437324238933148565504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-164422075457637146128506243456419 : Int) * 1080019724364547808332611584 + (279142438675697157868359375 : Int) * 276485049437324238933148565504000) * (276485049437324238933148565504000 : Int) = (-92961611156658673714206243456419 : Int) * 276485049437324238933148565504000 * 1080019724364547808332611584 := rfl
  have hBridge77 : ((q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.hi)) = N3.frac (-92961611156658673714206243456419) (276485049437324238933148565504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1382425247186621194665742827520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-369684988799 : Int) * 1382425247186621194665742827520000 ≤ (-464808055786266536842789119220941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685127142847795458227621052022784 rfl
  have hInt80 : (-464808055786266536842789119220941 : Int) * 1099511627776 < ((-369684988799 : Int)+1) * 1382425247186621194665742827520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697298104338825736438121775497215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.lo))) = N3.frac (-369684988799) 1099511627776 := root129_rdn_cert (-369684988799 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276485049437324238933148565504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-369684988796 : Int)-1) * 276485049437324238933148565504000 < (-92961611156658673714206243456419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237861946921408111733457452793855 rfl
  have hInt84 : (-92961611156658673714206243456419 : Int) * 1099511627776 ≤ (-369684988796 : Int) * 276485049437324238933148565504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38623102515916127199691112710144 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.hi))) = N3.frac (-369684988796) 1099511627776 := root129_rup_cert (-369684988796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P01.g.lo = N3.frac (-369684988799) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-369684988799 : Int) * 1099511627776 = (-369684988799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.lo))) = q11EdgeS002G019082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P01.g.hi = N3.frac (-92421247199) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-369684988796 : Int) * 274877906944 = (-92421247199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P01AtanValue.hi))) = q11EdgeS002G019082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P01.l.lo = N3.frac (1550520760285) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1550520760285 : Int) * 2199023255552 = (1550520760285 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.lo) = q11EdgeS002G019082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P01.l.hi = N3.frac (1550520760287) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1550520760287 : Int) * 2199023255552 = (1550520760287 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P01LogValue.hi) = q11EdgeS002G019082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P01.a.lo = N3.frac (816212182289) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (816212182289 : Int) * 549755813888 = (816212182289 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082P01AtanValue.lo = q11EdgeS002G019082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P01.a.hi = N3.frac (408106091145) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (408106091145 : Int) * 274877906944 = (408106091145 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G019082P01AtanValue.hi = q11EdgeS002G019082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P01_exact : edge (q11EdgeS002G019082X - pinnedEdge 1) q11EdgeS002G019082Y = q11EdgeS002G019082P01 := by
  rw [q11EdgeS002G019082P01U_exact]
  exact q11EdgeS002G019082P01AtU_exact

end Li2Lean.P0.Q11Data
end
