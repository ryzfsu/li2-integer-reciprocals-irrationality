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
def q11EdgeS002G019082F03U : Rat := ((7407481805322182188221 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082F03LogArgument : Rat := ((54918694420256006727693712000216871871144841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082F03AtanArgument : Rat := ((7407481805322182188221 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082F03U_exact : q11EdgeS002G019082X + frequencyEdge 3 = q11EdgeS002G019082F03U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 2 + (7 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (7407481805322182188221 : Int) * 1257308437913362645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G019082X + frequencyEdge 3) = N3.frac (7407481805322182188221) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082F03U = N3.frac (7407481805322182188221) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7407481805322182188221 : Int) * 1257308437913362645000 = (7407481805322182188221 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X + frequencyEdge 3) = q11EdgeS002G019082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082F03LogArgument_exact : q11EdgeS002G019082F03U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082F03LogArgument := by
  have hBridge1 : q11EdgeS002G019082F03U = N3.frac (7407481805322182188221) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7407481805322182188221 : Int) * (7407481805322182188221 : Int) * (1580824508048140089032503051281396025000000 : Int) = (54870786696179175419388087000216871871144841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082F03U * q11EdgeS002G019082F03U) = N3.frac (54870786696179175419388087000216871871144841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03U ^ 2) = (q11EdgeS002G019082F03U * q11EdgeS002G019082F03U) := pow_two q11EdgeS002G019082F03U
  have hBridge8 : (q11EdgeS002G019082F03U ^ 2) = N3.frac (54870786696179175419388087000216871871144841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54870786696179175419388087000216871871144841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (54918694420256006727693712000216871871144841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082F03U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (54918694420256006727693712000216871871144841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082F03LogArgument = N3.frac (54918694420256006727693712000216871871144841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54918694420256006727693712000216871871144841 : Int) * 1580824508048140089032503051281396025000000 = (54918694420256006727693712000216871871144841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082F03U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082F03AtanArgument_exact : q11EdgeS002G019082F03U / q11EdgeS002G019082Y = q11EdgeS002G019082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G019082F03U = N3.frac (7407481805322182188221) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7407481805322182188221 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (7407481805322182188221 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082F03U / q11EdgeS002G019082Y) = N3.frac (7407481805322182188221) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082F03AtanArgument = N3.frac (7407481805322182188221) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7407481805322182188221 : Int) * 218878331675000000000 = (7407481805322182188221 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082F03U / q11EdgeS002G019082Y) = q11EdgeS002G019082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082F03LogK : Int := 5
def q11EdgeS002G019082F03LogDown : Rat := ((1193675807899 : Rat) / 1099511627776)
def q11EdgeS002G019082F03LogUp : Rat := ((298418951975 : Rat) / 274877906944)
def q11EdgeS002G019082F03LogY : Rat := ((94164180123 : Rat) / 2293187435675)
theorem q11EdgeS002G019082F03LogK_exact : logRed q11EdgeS002G019082F03LogArgument = q11EdgeS002G019082F03LogK := by
  have hBridge1 : q11EdgeS002G019082F03LogArgument = N3.frac (54918694420256006727693712000216871871144841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-143420456680069775736545563628866085463239 : Int) * 54918694420256006727693712000216871871144841 + (4982503873090546834877960070218837125979790 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082F03LogArgument.num = (54918694420256006727693712000216871871144841 : Int) ∧ q11EdgeS002G019082F03LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (-143420456680069775736545563628866085463239) (4982503873090546834877960070218837125979790) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54918694420256006727693712000216871871144841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54918694420256006727693712000216871871144841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54918694420256006727693712000216871871144841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50586384257540482849040097641004672800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54918694420256006727693712000216871871144841 : Int) * 1 * (50586384257540482849040097641004672800000000 : Int) = (54918694420256006727693712000216871871144841 : Int) * 1580824508048140089032503051281396025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082F03LogArgument / pow2z (5 : Int)) = N3.frac (54918694420256006727693712000216871871144841) (50586384257540482849040097641004672800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50586384257540482849040097641004672800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50586384257540482849040097641004672799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54918694420256006727693712000216871871144841 : Int) * 3 ≤ (4 : Int) * 50586384257540482849040097641004672800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37589453769393911213079254563368075586565477 rfl
  have hBridge42 : (q11EdgeS002G019082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50586384257540482849040097641004672800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50586384257540482849040097641004672799999999 rfl
  have hInt45 : (2 : Int) * 50586384257540482849040097641004672800000000 ≤ (54918694420256006727693712000216871871144841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63583314745687054485000940718641270013434523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G019082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54918694420256006727693712000216871871144841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G019082F03LogDown_exact : rdn (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK) = q11EdgeS002G019082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogArgument = N3.frac (54918694420256006727693712000216871871144841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50586384257540482849040097641004672800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54918694420256006727693712000216871871144841 : Int) * 1 * (50586384257540482849040097641004672800000000 : Int) = (54918694420256006727693712000216871871144841 : Int) * 1580824508048140089032503051281396025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK) = N3.frac (54918694420256006727693712000216871871144841) (50586384257540482849040097641004672800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50586384257540482849040097641004672800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193675807899 : Int) * 50586384257540482849040097641004672800000000 ≤ (54918694420256006727693712000216871871144841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39519436281628651446100781487140605374703616 rfl
  have hInt18 : (54918694420256006727693712000216871871144841 : Int) * 1099511627776 < ((1193675807899 : Int)+1) * 50586384257540482849040097641004672800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11066947975911831402939316153864067425296383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK)) = N3.frac (1193675807899) 1099511627776 := root129_rdn_cert (1193675807899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F03LogDown = N3.frac (1193675807899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193675807899 : Int) * 1099511627776 = (1193675807899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK)) = q11EdgeS002G019082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F03LogUp_exact : rup (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK) = q11EdgeS002G019082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogArgument = N3.frac (54918694420256006727693712000216871871144841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50586384257540482849040097641004672800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54918694420256006727693712000216871871144841 : Int) * 1 * (50586384257540482849040097641004672800000000 : Int) = (54918694420256006727693712000216871871144841 : Int) * 1580824508048140089032503051281396025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK) = N3.frac (54918694420256006727693712000216871871144841) (50586384257540482849040097641004672800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50586384257540482849040097641004672800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193675807900 : Int)-1) * 50586384257540482849040097641004672800000000 < (54918694420256006727693712000216871871144841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39519436281628651446100781487140605374703615 rfl
  have hInt18 : (54918694420256006727693712000216871871144841 : Int) * 1099511627776 ≤ (1193675807900 : Int) * 50586384257540482849040097641004672800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11066947975911831402939316153864067425296384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK)) = N3.frac (1193675807900) 1099511627776 := root129_rup_cert (1193675807900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F03LogUp = N3.frac (298418951975) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193675807900 : Int) * 274877906944 = (298418951975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082F03LogArgument / pow2z q11EdgeS002G019082F03LogK)) = q11EdgeS002G019082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F03LogY_exact : logCoordinate q11EdgeS002G019082F03LogDown = q11EdgeS002G019082F03LogY := by
  have hBridge1 : q11EdgeS002G019082F03LogDown = N3.frac (1193675807899) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1193675807899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (94164180123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082F03LogDown - (1 : Rat)) = N3.frac (94164180123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1193675807899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2293187435675 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082F03LogDown + (1 : Rat)) = N3.frac (2293187435675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94164180123 : Int) * 1099511627776 * (2293187435675 : Int) = (94164180123 : Int) * 1099511627776 * (2293187435675 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082F03LogDown - (1 : Rat)) / (q11EdgeS002G019082F03LogDown + (1 : Rat))) = N3.frac (94164180123) (2293187435675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082F03LogDown = ((q11EdgeS002G019082F03LogDown - (1 : Rat)) / (q11EdgeS002G019082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082F03LogDown = N3.frac (94164180123) (2293187435675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt23 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94164180123 : Int) * 2293187435675 = (94164180123 : Int) * 2293187435675 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082F03LogDown = q11EdgeS002G019082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082F03LogH0 : Rat := ((309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668 : Rat) / 309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125)
def q11EdgeS002G019082F03LogH1 : Rat := ((58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501 : Rat) / 176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375)
def q11EdgeS002G019082F03LogH2 : Rat := ((2242236771166437035937637767687614660344068247018956560003143518303488532448 : Rat) / 11197679859081541628827287460533502076540817801877393562345917746399658203125)
def q11EdgeS002G019082F03LogH3 : Rat := ((304593661555703036169642919113565207715030111916487 : Rat) / 2129359255017092562083965206275451786729396311328125)
def q11EdgeS002G019082F03LogH4 : Rat := ((57925596801878635984418036 : Rat) / 520612152898630544007856875)
def q11EdgeS002G019082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F03LogP1 : Rat := ((8866892818236788295129 : Rat) / 5258708615137682262705625)
def q11EdgeS002G019082F03LogP2 : Rat := ((78621788250099133990987657663754098405126641 : Rat) / 27654016298923280027064483198382490736745406640625)
def q11EdgeS002G019082F03LogP3 : Rat := ((697130969591737518172442356668349175175564091562600773275728431689 : Rat) / 145424413754305735439315421565370156838192438985420695614882048654541015625)
def q11EdgeS002G019082F03LogP4 : Rat := ((6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881 : Rat) / 764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625)
def q11EdgeS002G019082F03LogP5 : Rat := ((54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649 : Rat) / 4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625)
def q11EdgeS002G019082F03LogP6 : Rat := ((485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721 : Rat) / 21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625)
theorem q11EdgeS002G019082F03LogH6_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 6 0 = q11EdgeS002G019082F03LogH6 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082F03LogH5_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 5 1 = q11EdgeS002G019082F03LogH5 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8866892818236788295129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5258708615137682262705625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH6)) = q11EdgeS002G019082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 5 0 q11EdgeS002G019082F03LogH6 q11EdgeS002G019082F03LogH5 q11EdgeS002G019082F03LogH6_exact hBridge32
theorem q11EdgeS002G019082F03LogH4_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 4 2 = q11EdgeS002G019082F03LogH4 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH4 = N3.frac (57925596801878635984418036) (520612152898630544007856875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57845794766514504889761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8866892818236788295129 : Int) * (1 : Int) * (57845794766514504889761875 : Int) = (8866892818236788295129 : Int) * 5258708615137682262705625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH5) = N3.frac (8866892818236788295129) (57845794766514504889761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57845794766514504889761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520612152898630544007856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57845794766514504889761875 + (8866892818236788295129 : Int) * 9) * (520612152898630544007856875 : Int) = (57925596801878635984418036 : Int) * 9 * 57845794766514504889761875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH5)) = N3.frac (57925596801878635984418036) (520612152898630544007856875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520612152898630544007856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520612152898630544007856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57925596801878635984418036 : Int) * 520612152898630544007856875 = (57925596801878635984418036 : Int) * 520612152898630544007856875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH5)) = q11EdgeS002G019082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 4 1 q11EdgeS002G019082F03LogH5 q11EdgeS002G019082F03LogH4 q11EdgeS002G019082F03LogH5_exact hBridge32
theorem q11EdgeS002G019082F03LogH3_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 3 3 = q11EdgeS002G019082F03LogH3 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH3 = N3.frac (304593661555703036169642919113565207715030111916487) (2129359255017092562083965206275451786729396311328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F03LogH4 = N3.frac (57925596801878635984418036) (520612152898630544007856875) := rfl
  have hInt19 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520612152898630544007856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304194179288156080297709315182207398104199473046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8866892818236788295129 : Int) * (57925596801878635984418036 : Int) * (304194179288156080297709315182207398104199473046875 : Int) = (57068895363850838847657704479687087261519838516 : Int) * 5258708615137682262705625 * 520612152898630544007856875 := rfl
  have hBridge23 : ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH4) = N3.frac (57068895363850838847657704479687087261519838516) (304194179288156080297709315182207398104199473046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304194179288156080297709315182207398104199473046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2129359255017092562083965206275451786729396311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304194179288156080297709315182207398104199473046875 + (57068895363850838847657704479687087261519838516 : Int) * 7) * (2129359255017092562083965206275451786729396311328125 : Int) = (304593661555703036169642919113565207715030111916487 : Int) * 7 * 304194179288156080297709315182207398104199473046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH4)) = N3.frac (304593661555703036169642919113565207715030111916487) (2129359255017092562083965206275451786729396311328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2129359255017092562083965206275451786729396311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2129359255017092562083965206275451786729396311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304593661555703036169642919113565207715030111916487 : Int) * 2129359255017092562083965206275451786729396311328125 = (304593661555703036169642919113565207715030111916487 : Int) * 2129359255017092562083965206275451786729396311328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH4)) = q11EdgeS002G019082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 3 2 q11EdgeS002G019082F03LogH4 q11EdgeS002G019082F03LogH3 q11EdgeS002G019082F03LogH4_exact hBridge32
theorem q11EdgeS002G019082F03LogH2_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 2 4 = q11EdgeS002G019082F03LogH2 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH2 = N3.frac (2242236771166437035937637767687614660344068247018956560003143518303488532448) (11197679859081541628827287460533502076540817801877393562345917746399658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F03LogH3 = N3.frac (304593661555703036169642919113565207715030111916487) (2129359255017092562083965206275451786729396311328125) := rfl
  have hInt19 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2129359255017092562083965206275451786729396311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8866892818236788295129 : Int) * (304593661555703036169642919113565207715030111916487 : Int) * (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) = (2700799350128710172180275580914245035904686643477847533959969023556891823 : Int) * 5258708615137682262705625 * 2129359255017092562083965206275451786729396311328125 := rfl
  have hBridge23 : ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH3) = N3.frac (2700799350128710172180275580914245035904686643477847533959969023556891823) (11197679859081541628827287460533502076540817801877393562345917746399658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11197679859081541628827287460533502076540817801877393562345917746399658203125 + (2700799350128710172180275580914245035904686643477847533959969023556891823 : Int) * 5) * (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) = (2242236771166437035937637767687614660344068247018956560003143518303488532448 : Int) * 5 * 11197679859081541628827287460533502076540817801877393562345917746399658203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH3)) = N3.frac (2242236771166437035937637767687614660344068247018956560003143518303488532448) (11197679859081541628827287460533502076540817801877393562345917746399658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2242236771166437035937637767687614660344068247018956560003143518303488532448 : Int) * 11197679859081541628827287460533502076540817801877393562345917746399658203125 = (2242236771166437035937637767687614660344068247018956560003143518303488532448 : Int) * 11197679859081541628827287460533502076540817801877393562345917746399658203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH3)) = q11EdgeS002G019082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 2 3 q11EdgeS002G019082F03LogH3 q11EdgeS002G019082F03LogH2 q11EdgeS002G019082F03LogH3_exact hBridge32
theorem q11EdgeS002G019082F03LogH1_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 1 5 = q11EdgeS002G019082F03LogH1 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH1 = N3.frac (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501) (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F03LogH2 = N3.frac (2242236771166437035937637767687614660344068247018956560003143518303488532448) (11197679859081541628827287460533502076540817801877393562345917746399658203125) := rfl
  have hInt19 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11197679859081541628827287460533502076540817801877393562345917746399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58885335544505810851046739660257518022757330980896802033105479216851027640049442929111364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8866892818236788295129 : Int) * (2242236771166437035937637767687614660344068247018956560003143518303488532448 : Int) * (58885335544505810851046739660257518022757330980896802033105479216851027640049442929111364288330078125 : Int) = (19881673123042125458924702548639860250330639788465814156505501680256108957288321014475564116845792 : Int) * 5258708615137682262705625 * 11197679859081541628827287460533502076540817801877393562345917746399658203125 := rfl
  have hBridge23 : ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH2) = N3.frac (19881673123042125458924702548639860250330639788465814156505501680256108957288321014475564116845792) (58885335544505810851046739660257518022757330980896802033105479216851027640049442929111364288330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58885335544505810851046739660257518022757330980896802033105479216851027640049442929111364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58885335544505810851046739660257518022757330980896802033105479216851027640049442929111364288330078125 + (19881673123042125458924702548639860250330639788465814156505501680256108957288321014475564116845792 : Int) * 3) * (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 : Int) = (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501 : Int) * 3 * 58885335544505810851046739660257518022757330980896802033105479216851027640049442929111364288330078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH2)) = N3.frac (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501) (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501 : Int) * 176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 = (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501 : Int) * 176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH2)) = q11EdgeS002G019082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 1 4 q11EdgeS002G019082F03LogH2 q11EdgeS002G019082F03LogH1 q11EdgeS002G019082F03LogH2_exact hBridge32
theorem q11EdgeS002G019082F03LogH0_exact : hsum (q11EdgeS002G019082F03LogY ^ 2) 0 6 = q11EdgeS002G019082F03LogH0 := by
  have hBridge1 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt2 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge6 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge8 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F03LogH0 = N3.frac (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668) (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F03LogH1 = N3.frac (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501) (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375) := rfl
  have hInt19 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8866892818236788295129 : Int) * (58944980563874937227423513767903437603508322900262199475574995721891795966921307892154790980680615501 : Int) * (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) = (174219608277643250868724791448333539258135864639464330698524803635909404048728045836577749755191450629373693579513386731543 : Int) * 5258708615137682262705625 * 176656006633517432553140218980772554068271992942690406099316437650553082920148328787334092864990234375 := rfl
  have hBridge23 : ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH1) = N3.frac (174219608277643250868724791448333539258135864639464330698524803635909404048728045836577749755191450629373693579513386731543) (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 + (174219608277643250868724791448333539258135864639464330698524803635909404048728045836577749755191450629373693579513386731543 : Int) * 1) * (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) = (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668 : Int) * 1 * 309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH1)) = N3.frac (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668) (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668 : Int) * 309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 = (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668 : Int) * 309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F03LogY ^ 2) * q11EdgeS002G019082F03LogH1)) = q11EdgeS002G019082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 0 5 q11EdgeS002G019082F03LogH1 q11EdgeS002G019082F03LogH0 q11EdgeS002G019082F03LogH1_exact hBridge32
theorem q11EdgeS002G019082F03LogP0_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F03LogP0 := by
  have hBridge1 : q11EdgeS002G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082F03LogP1_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F03LogP1 := by
  have hBridge1 : q11EdgeS002G019082F03LogP1 = N3.frac (8866892818236788295129) (5258708615137682262705625) := rfl
  have hBridge2 : q11EdgeS002G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt4 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge8 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge10 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8866892818236788295129 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 1 * 5258708615137682262705625 := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogP0 * (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8866892818236788295129 : Int) * 5258708615137682262705625 = (8866892818236788295129 : Int) * 5258708615137682262705625 := rfl
  have hBridge19 : (q11EdgeS002G019082F03LogP0 * (q11EdgeS002G019082F03LogY ^ 2)) = q11EdgeS002G019082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 0 q11EdgeS002G019082F03LogP0 q11EdgeS002G019082F03LogP1 q11EdgeS002G019082F03LogP0_exact hBridge19
theorem q11EdgeS002G019082F03LogP2_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F03LogP2 := by
  have hBridge1 : q11EdgeS002G019082F03LogP2 = N3.frac (78621788250099133990987657663754098405126641) (27654016298923280027064483198382490736745406640625) := rfl
  have hBridge2 : q11EdgeS002G019082F03LogP1 = N3.frac (8866892818236788295129) (5258708615137682262705625) := rfl
  have hBridge3 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt4 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge8 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge10 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge9.trans hBridge8
  have hInt11 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27654016298923280027064483198382490736745406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8866892818236788295129 : Int) * (8866892818236788295129 : Int) * (27654016298923280027064483198382490736745406640625 : Int) = (78621788250099133990987657663754098405126641 : Int) * 5258708615137682262705625 * 5258708615137682262705625 := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogP1 * (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (78621788250099133990987657663754098405126641) (27654016298923280027064483198382490736745406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27654016298923280027064483198382490736745406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27654016298923280027064483198382490736745406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78621788250099133990987657663754098405126641 : Int) * 27654016298923280027064483198382490736745406640625 = (78621788250099133990987657663754098405126641 : Int) * 27654016298923280027064483198382490736745406640625 := rfl
  have hBridge19 : (q11EdgeS002G019082F03LogP1 * (q11EdgeS002G019082F03LogY ^ 2)) = q11EdgeS002G019082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 1 q11EdgeS002G019082F03LogP1 q11EdgeS002G019082F03LogP2 q11EdgeS002G019082F03LogP1_exact hBridge19
theorem q11EdgeS002G019082F03LogP3_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F03LogP3 := by
  have hBridge1 : q11EdgeS002G019082F03LogP3 = N3.frac (697130969591737518172442356668349175175564091562600773275728431689) (145424413754305735439315421565370156838192438985420695614882048654541015625) := rfl
  have hBridge2 : q11EdgeS002G019082F03LogP2 = N3.frac (78621788250099133990987657663754098405126641) (27654016298923280027064483198382490736745406640625) := rfl
  have hBridge3 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt4 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge8 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge10 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge9.trans hBridge8
  have hInt11 : (27654016298923280027064483198382490736745406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145424413754305735439315421565370156838192438985420695614882048654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78621788250099133990987657663754098405126641 : Int) * (8866892818236788295129 : Int) * (145424413754305735439315421565370156838192438985420695614882048654541015625 : Int) = (697130969591737518172442356668349175175564091562600773275728431689 : Int) * 27654016298923280027064483198382490736745406640625 * 5258708615137682262705625 := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogP2 * (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (697130969591737518172442356668349175175564091562600773275728431689) (145424413754305735439315421565370156838192438985420695614882048654541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145424413754305735439315421565370156838192438985420695614882048654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145424413754305735439315421565370156838192438985420695614882048654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697130969591737518172442356668349175175564091562600773275728431689 : Int) * 145424413754305735439315421565370156838192438985420695614882048654541015625 = (697130969591737518172442356668349175175564091562600773275728431689 : Int) * 145424413754305735439315421565370156838192438985420695614882048654541015625 := rfl
  have hBridge19 : (q11EdgeS002G019082F03LogP2 * (q11EdgeS002G019082F03LogY ^ 2)) = q11EdgeS002G019082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 2 q11EdgeS002G019082F03LogP2 q11EdgeS002G019082F03LogP3 q11EdgeS002G019082F03LogP2_exact hBridge19
theorem q11EdgeS002G019082F03LogP4_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F03LogP4 := by
  have hBridge1 : q11EdgeS002G019082F03LogP4 = N3.frac (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881) (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625) := rfl
  have hBridge2 : q11EdgeS002G019082F03LogP3 = N3.frac (697130969591737518172442356668349175175564091562600773275728431689) (145424413754305735439315421565370156838192438985420695614882048654541015625) := rfl
  have hBridge3 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt4 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge8 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge10 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge9.trans hBridge8
  have hInt11 : (145424413754305735439315421565370156838192438985420695614882048654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (697130969591737518172442356668349175175564091562600773275728431689 : Int) * (8866892818236788295129 : Int) * (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 : Int) = (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881 : Int) * 145424413754305735439315421565370156838192438985420695614882048654541015625 * 5258708615137682262705625 := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogP3 * (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881) (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881 : Int) * 764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 = (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881 : Int) * 764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 := rfl
  have hBridge19 : (q11EdgeS002G019082F03LogP3 * (q11EdgeS002G019082F03LogY ^ 2)) = q11EdgeS002G019082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 3 q11EdgeS002G019082F03LogP3 q11EdgeS002G019082F03LogP4 q11EdgeS002G019082F03LogP3_exact hBridge19
theorem q11EdgeS002G019082F03LogP5_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F03LogP5 := by
  have hBridge1 : q11EdgeS002G019082F03LogP5 = N3.frac (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649) (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625) := rfl
  have hBridge2 : q11EdgeS002G019082F03LogP4 = N3.frac (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881) (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625) := rfl
  have hBridge3 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt4 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge8 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge10 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge9.trans hBridge8
  have hInt11 : (764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6181385587643426245795627885954497990745958478239814384461782655342814509577231247942881 : Int) * (8866892818236788295129 : Int) * (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 : Int) = (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649 : Int) * 764744617461114426636970644938409324970874428323335091339032197621441917403239518559887847900390625 * 5258708615137682262705625 := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogP4 * (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649) (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649 : Int) * 4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 = (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649 : Int) * 4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 := rfl
  have hBridge19 : (q11EdgeS002G019082F03LogP4 * (q11EdgeS002G019082F03LogY ^ 2)) = q11EdgeS002G019082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 4 q11EdgeS002G019082F03LogP4 q11EdgeS002G019082F03LogP5 q11EdgeS002G019082F03LogP4_exact hBridge19
theorem q11EdgeS002G019082F03LogP6_exact : (q11EdgeS002G019082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F03LogP6 := by
  have hBridge1 : q11EdgeS002G019082F03LogP6 = N3.frac (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721) (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625) := rfl
  have hBridge2 : q11EdgeS002G019082F03LogP5 = N3.frac (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649) (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625) := rfl
  have hBridge3 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hInt4 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge8 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge10 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge9.trans hBridge8
  have hInt11 : (4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54809683473827885478591014307276660940218025717328610974246700315042287366091311619473185642885237880362526649 : Int) * (8866892818236788295129 : Int) * (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 : Int) = (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721 : Int) * 4021569108222933632180616860035929300139103438185670405698467414639447005455989822495659755198371068201792969608306884765625 * 5258708615137682262705625 := rfl
  have hBridge15 : (q11EdgeS002G019082F03LogP5 * (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721) (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721 : Int) * 21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 = (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721 : Int) * 21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 := rfl
  have hBridge19 : (q11EdgeS002G019082F03LogP5 * (q11EdgeS002G019082F03LogY ^ 2)) = q11EdgeS002G019082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03LogY ^ 2) 5 q11EdgeS002G019082F03LogP5 q11EdgeS002G019082F03LogP6 q11EdgeS002G019082F03LogP5_exact hBridge19
def q11EdgeS002G019082F03LogPositive : QI := ⟨((3900965283079 : Rat) / 1099511627776), ((3900965283081 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F03LogPositive_exact : logPos q11EdgeS002G019082F03LogArgument q11EdgeS002G019082F03LogK = q11EdgeS002G019082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082F03LogArgument q11EdgeS002G019082F03LogK q11EdgeS002G019082F03LogDown q11EdgeS002G019082F03LogUp q11EdgeS002G019082F03LogY q11EdgeS002G019082F03LogH0 q11EdgeS002G019082F03LogP6 q11EdgeS002G019082F03LogPositive
    q11EdgeS002G019082F03LogDown_exact q11EdgeS002G019082F03LogUp_exact q11EdgeS002G019082F03LogY_exact q11EdgeS002G019082F03LogH0_exact q11EdgeS002G019082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03LogDown = N3.frac (1193675807899) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F03LogUp = N3.frac (298418951975) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G019082F03LogY = N3.frac (94164180123) (2293187435675) := rfl
  have hBridge7 : q11EdgeS002G019082F03LogH0 = N3.frac (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668) (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125) := rfl
  have hBridge8 : q11EdgeS002G019082F03LogP6 = N3.frac (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721) (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1193675807899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193675807898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2293187435675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293187435674 rfl
  have hInt15 : (0 : Int) * 2293187435675 ≤ (94164180123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94164180123 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G019082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94164180123 : Int) * (309835040941443532928776223014214889649969100604936085569480515730873328824159944378002378900029763702167432353419143513684668 : Int) * (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) = (29175362603627168330338765993870148858428258810747509824467104314820891127494804796571877205664897279312021425631778024738990192975454164 : Int) * 2293187435675 * 309660821333165889677907498222766556110710964740296621238781990927237419420111216332165801150274572251538058659839630126953125 := rfl
  have hBridge21 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0) = N3.frac (29175362603627168330338765993870148858428258810747509824467104314820891127494804796571877205664897279312021425631778024738990192975454164) (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (29175362603627168330338765993870148858428258810747509824467104314820891127494804796571877205664897279312021425631778024738990192975454164 : Int) * (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) = (58350725207254336660677531987740297716856517621495019648934208629641782254989609593143754411329794558624042851263556049477980385950908328 : Int) * 1 * 710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) = N3.frac (58350725207254336660677531987740297716856517621495019648934208629641782254989609593143754411329794558624042851263556049477980385950908328) (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48496924383901459392761495120248000276299807882994092770543477954740983224507272447495468380922155591769676656642505781913675235627875938454966247081756591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94164180123 : Int) * (485991588763916060224572988814581292536719227070086371292624569048492351105339838149863996283394352185117346086644359235675539392721 : Int) * (48496924383901459392761495120248000276299807882994092770543477954740983224507272447495468380922155591769676656642505781913675235627875938454966247081756591796875 : Int) = (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * 2293187435675 * 21148260115783507166568627122629501486224955867941186220429110826674023450029197730505513568205528709096099149872866303992063553423941135406494140625 := rfl
  have hBridge31 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) = N3.frac (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683) (48496924383901459392761495120248000276299807882994092770543477954740983224507272447495468380922155591769676656642505781913675235627875938454966247081756591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2293187435675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94164180123 : Int) * (94164180123 : Int) * (5258708615137682262705625 : Int) = (8866892818236788295129 : Int) * 2293187435675 * 2293187435675 := rfl
  have hBridge36 : (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) = N3.frac (8866892818236788295129) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G019082F03LogY ^ 2) = (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogY) := pow_two q11EdgeS002G019082F03LogY
  have hBridge38 : (q11EdgeS002G019082F03LogY ^ 2) = N3.frac (8866892818236788295129) (5258708615137682262705625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5258708615137682262705625 - (8866892818236788295129 : Int) * 1) * (5258708615137682262705625 : Int) = (5249841722319445474410496 : Int) * 1 * 5258708615137682262705625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2)) = N3.frac (5249841722319445474410496) (5258708615137682262705625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48496924383901459392761495120248000276299807882994092770543477954740983224507272447495468380922155591769676656642505781913675235627875938454966247081756591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5258708615137682262705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48415152020761135477862606250404248632204504536878415453091935091067588020891857883427494675372299855286638428543775706066376964467085803520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5249841722319445474410496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * 5258708615137682262705625 * (48415152020761135477862606250404248632204504536878415453091935091067588020891857883427494675372299855286638428543775706066376964467085803520000000000000000000000 : Int) = (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * 48496924383901459392761495120248000276299807882994092770543477954740983224507272447495468380922155591769676656642505781913675235627875938454966247081756591796875 * (5249841722319445474410496 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))) = N3.frac (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683) (48415152020761135477862606250404248632204504536878415453091935091067588020891857883427494675372299855286638428543775706066376964467085803520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48415152020761135477862606250404248632204504536878415453091935091067588020891857883427494675372299855286638428543775706066376964467085803520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * (24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 : Int) = (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * 1 * 48415152020761135477862606250404248632204504536878415453091935091067588020891857883427494675372299855286638428543775706066376964467085803520000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2)))) = N3.frac (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683) (24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G019082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G019082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G019082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G019082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((298418951975 : Int) * 1099511627776 - (1193675807899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G019082F03LogUp - q11EdgeS002G019082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193675807899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193675807899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1193675807899 : Int) = (1 : Int) * 1099511627776 * (1193675807899 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G019082F03LogUp - q11EdgeS002G019082F03LogDown) / q11EdgeS002G019082F03LogDown) = N3.frac (1) (1193675807899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((58350725207254336660677531987740297716856517621495019648934208629641782254989609593143754411329794558624042851263556049477980385950908328 : Int) * 24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 - (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * 710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375) * (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 : Int) = (153166035860320390857592494960133916528126097619181598638134145270964900835907668683524148128745479432881073561781963594072857409765880598910084732015010278984753 : Int) * 710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 * 24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) = N3.frac (153166035860320390857592494960133916528126097619181598638134145270964900835907668683524148128745479432881073561781963594072857409765880598910084732015010278984753) (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G019082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((153166035860320390857592494960133916528126097619181598638134145270964900835907668683524148128745479432881073561781963594072857409765880598910084732015010278984753 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000) * (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 : Int) = (6613240063877876450204403911821870478477776624428865373234396525852519987310540575818290956248486910511745830195377126291087161913286251109956672042141695320443953 : Int) * 1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogK : Rat) * L2.lo)) = N3.frac (6613240063877876450204403911821870478477776624428865373234396525852519987310540575818290956248486910511745830195377126291087161913286251109956672042141695320443953) (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((58350725207254336660677531987740297716856517621495019648934208629641782254989609593143754411329794558624042851263556049477980385950908328 : Int) * 24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 + (45762999502628334817839206749496697079253784889304950611566156261297484471070978666671460413982148333000288416794508607710070098961362279084683 : Int) * 710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375) * (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) = (30633207172064079581018883672979495695072787408334589768643403644785459003419146584667351334735238820057195463006561375223454719224041237252175994412960251605187 : Int) * 710110304802017021379860647549320658711672278633906151197429215634802693351909285704064472558730111663662071812825368517568111419677734375 * 24207576010380567738931303125202124316102252268439207726545967545533794010445928941713747337686149927643319214271887853033188482233542901760000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) = N3.frac (30633207172064079581018883672979495695072787408334589768643403644785459003419146584667351334735238820057195463006561375223454719224041237252175994412960251605187) (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193675807899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30633207172064079581018883672979495695072787408334589768643403644785459003419146584667351334735238820057195463006561375223454719224041237252175994412960251605187 : Int) * 1193675807899 + (1 : Int) * 372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000) * (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) = (30633207172376389395872234570813667524757187001415811905496132115940780830790810912076930035664024969834115554540473106426699610476992588548175994412960251605187 : Int) * 372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 * 1193675807899 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogUp - q11EdgeS002G019082F03LogDown) / q11EdgeS002G019082F03LogDown)) = N3.frac (30633207172376389395872234570813667524757187001415811905496132115940780830790810912076930035664024969834115554540473106426699610476992588548175994412960251605187) (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G019082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((30633207172376389395872234570813667524757187001415811905496132115940780830790810912076930035664024969834115554540473106426699610476992588548175994412960251605187 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000) * (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Int) = (1322648012775887601267098501295960283630585002703993130397088481656921617120661431840036393798416647714119025426261339190258096090680002055441048969570280063332547 : Int) * 372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogUp - q11EdgeS002G019082F03LogDown) / q11EdgeS002G019082F03LogDown)) + ((q11EdgeS002G019082F03LogK : Rat) * L2.hi)) = N3.frac (1322648012775887601267098501295960283630585002703993130397088481656921617120661431840036393798416647714119025426261339190258096090680002055441048969570280063332547) (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900965283079 : Int) * 1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 ≤ (6613240063877876450204403911821870478477776624428865373234396525852519987310540575818290956248486910511745830195377126291087161913286251109956672042141695320443953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542807477452541426185185385230322500974735126146784327116382152141336381032912359362888098098682760211892366600139454857037826945856714320925491021572694006038528 rfl
  have hInt114 : (6613240063877876450204403911821870478477776624428865373234396525852519987310540575818290956248486910511745830195377126291087161913286251109956672042141695320443953 : Int) * 1099511627776 < ((3900965283079 : Int)+1) * 1863983352799303715897710340640563572339873424669818994944039501006102138804336528511958545001833544428535579498935364683555513131982803435520000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321175875346762289712524955410241071365138298523034667827657348864765757771424169149070446903150784216643212898795909826517686186126089114594508978427305993961471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogK : Rat) * L2.lo))) = N3.frac (3900965283079) 1099511627776 := root129_rdn_cert (3900965283079 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900965283081 : Int)-1) * 372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 < (1322648012775887601267098501295960283630585002703993130397088481656921617120661431840036393798416647714119025426261339190258096090680002055441048969570280063332547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79154649642010252299476087001084974506946069177353557507969875930261388573918858717537587467748402256089420776507613066200321601958884740826123666969123170025471 rfl
  have hInt118 : (1322648012775887601267098501295960283630585002703993130397088481656921617120661431840036393798416647714119025426261339190258096090680002055441048969570280063332547 : Int) * 1099511627776 ≤ (3900965283081 : Int) * 372796670559860743179542068128112714467974684933963798988807900201220427760867305702391709000366708885707115899787072936711102626396560687104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293642020917850490880065981127027739961028615756610241480838024270959039186948446984854121532618306629617695123279459870510781024437675946277876333030876829974528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogUp - q11EdgeS002G019082F03LogDown) / q11EdgeS002G019082F03LogDown)) + ((q11EdgeS002G019082F03LogK : Rat) * L2.hi))) = N3.frac (3900965283081) 1099511627776 := root129_rup_cert (3900965283081 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G019082F03LogPositive.lo = N3.frac (3900965283079) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G019082F03LogPositive.hi = N3.frac (3900965283081) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900965283079 : Int) * 1099511627776 = (3900965283079 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogK : Rat) * L2.lo))) = q11EdgeS002G019082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900965283081 : Int) * 1099511627776 = (3900965283081 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F03LogY * q11EdgeS002G019082F03LogP6) / ((1 : Rat) - (q11EdgeS002G019082F03LogY ^ 2))))) + ((q11EdgeS002G019082F03LogUp - q11EdgeS002G019082F03LogDown) / q11EdgeS002G019082F03LogDown)) + ((q11EdgeS002G019082F03LogK : Rat) * L2.hi))) = q11EdgeS002G019082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G019082F03LogValue : QI := ⟨((3900965283079 : Rat) / 1099511627776), ((3900965283081 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F03LogValue_exact : logI q11EdgeS002G019082F03LogArgument = q11EdgeS002G019082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082F03LogArgument q11EdgeS002G019082F03LogK q11EdgeS002G019082F03LogPositive q11EdgeS002G019082F03LogValue q11EdgeS002G019082F03LogK_exact q11EdgeS002G019082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03LogArgument = N3.frac (54918694420256006727693712000216871871144841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (54918694420256006727693712000216871871144841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54918694420256006727693712000216871871144840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F03LogPositive.lo = N3.frac (3900965283079) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082F03LogPositive.hi = N3.frac (3900965283081) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082F03LogValue.lo = N3.frac (3900965283079) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082F03LogValue.hi = N3.frac (3900965283081) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3900965283079 : Int) * 1099511627776 = (3900965283079 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082F03LogPositive.lo = q11EdgeS002G019082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3900965283081 : Int) * 1099511627776 = (3900965283081 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082F03LogPositive.hi = q11EdgeS002G019082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082F03AtanMagnitude : Rat := ((7407481805322182188221 : Rat) / 218878331675000000000)
def q11EdgeS002G019082F03AtanReduced : Rat := ((218878331675000000000 : Rat) / 7407481805322182188221)
def q11EdgeS002G019082F03AtanRatio : Rat := ((218878331675000000000 : Rat) / 7407481805322182188221)
def q11EdgeS002G019082F03AtanDown : Rat := ((32488675243 : Rat) / 1099511627776)
def q11EdgeS002G019082F03AtanUp : Rat := ((8122168811 : Rat) / 274877906944)
def q11EdgeS002G019082F03AtanIndex : Nat := 0
theorem q11EdgeS002G019082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082F03AtanArgument = q11EdgeS002G019082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082F03AtanArgument = N3.frac (7407481805322182188221) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (7407481805322182188221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7407481805322182188221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082F03AtanMagnitude = N3.frac (7407481805322182188221) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7407481805322182188221 : Int) * 218878331675000000000 = (7407481805322182188221 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082F03AtanArgument = q11EdgeS002G019082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082F03AtanMagnitude = q11EdgeS002G019082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G019082F03AtanMagnitude = N3.frac (7407481805322182188221) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (7407481805322182188221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7188603473647182188220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (7407481805322182188221 : Int) = (218878331675000000000 : Int) * 1 * (7407481805322182188221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082F03AtanMagnitude) = N3.frac (218878331675000000000) (7407481805322182188221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082F03AtanReduced = N3.frac (218878331675000000000) (7407481805322182188221) := rfl
  have hInt14 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 7407481805322182188221 = (218878331675000000000 : Int) * 7407481805322182188221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082F03AtanMagnitude) = q11EdgeS002G019082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082F03AtanIndex_exact : atIdx q11EdgeS002G019082F03AtanReduced = q11EdgeS002G019082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G019082F03AtanReduced = N3.frac (218878331675000000000) (7407481805322182188221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7407481805322182188221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7407481805322182188220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 7407481805322182188221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5656455151922182188220 rfl
  have hBridge13 : q11EdgeS002G019082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082F03AtanIndex]
theorem q11EdgeS002G019082F03AtanRatio_exact : (q11EdgeS002G019082F03AtanReduced - (q11EdgeS002G019082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082F03AtanReduced * ((q11EdgeS002G019082F03AtanIndex : Rat) / 4)) = q11EdgeS002G019082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G019082F03AtanReduced = N3.frac (218878331675000000000) (7407481805322182188221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 7407481805322182188221) * (7407481805322182188221 : Int) = (218878331675000000000 : Int) * 7407481805322182188221 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082F03AtanReduced - ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (7407481805322182188221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7407481805322182188221 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082F03AtanReduced * ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082F03AtanReduced * ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (7407481805322182188221 : Int) = (218878331675000000000 : Int) * 7407481805322182188221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F03AtanReduced - ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F03AtanReduced * ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (7407481805322182188221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082F03AtanRatio = N3.frac (218878331675000000000) (7407481805322182188221) := rfl
  have hInt35 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7407481805322182188221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 7407481805322182188221 = (218878331675000000000 : Int) * 7407481805322182188221 := rfl
  have hBridge38 : ((q11EdgeS002G019082F03AtanReduced - ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F03AtanReduced * ((q11EdgeS002G019082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082F03AtanDown_exact : rdn q11EdgeS002G019082F03AtanRatio = q11EdgeS002G019082F03AtanDown := by
  have hBridge1 : q11EdgeS002G019082F03AtanRatio = N3.frac (218878331675000000000) (7407481805322182188221) := rfl
  have hInt2 : 0 < (7407481805322182188221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32488675243 : Int) * 7407481805322182188221 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3330744507608831087297 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((32488675243 : Int)+1) * 7407481805322182188221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076737297713351100923 rfl
  have hBridge5 : (rdn q11EdgeS002G019082F03AtanRatio) = N3.frac (32488675243) 1099511627776 := root129_rdn_cert (32488675243 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32488675243 : Int) * 1099511627776 = (32488675243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082F03AtanRatio) = q11EdgeS002G019082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082F03AtanUp_exact : rup q11EdgeS002G019082F03AtanRatio = q11EdgeS002G019082F03AtanUp := by
  have hBridge1 : q11EdgeS002G019082F03AtanRatio = N3.frac (218878331675000000000) (7407481805322182188221) := rfl
  have hInt2 : 0 < (7407481805322182188221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32488675244 : Int)-1) * 7407481805322182188221 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3330744507608831087296 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (32488675244 : Int) * 7407481805322182188221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4076737297713351100924 rfl
  have hBridge5 : (rup q11EdgeS002G019082F03AtanRatio) = N3.frac (32488675244) 1099511627776 := root129_rup_cert (32488675244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F03AtanUp = N3.frac (8122168811) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32488675244 : Int) * 274877906944 = (8122168811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082F03AtanRatio) = q11EdgeS002G019082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082F03AtanH0 : Rat := ((8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G019082F03AtanH1 : Rat := ((2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G019082F03AtanH2 : Rat := ((1223661929512118973244229092520467181607680874341009143877323102722404299213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G019082F03AtanH3 : Rat := ((144590477347084244367000062045406900821610658301839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G019082F03AtanH4 : Rat := ((13288684389589514831786495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F03AtanP1 : Rat := ((1055514019045121109049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082F03AtanP2 : Rat := ((1114109844400784287310130430343811749684401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082F03AtanP3 : Rat := ((1175958559521206341632538679835242433718760509637456348855244649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082F03AtanP4 : Rat := ((1241240745390739775786109231694683125513386492431096131269731812065909211123102728801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082F03AtanP5 : Rat := ((1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082F03AtanP6 : Rat := ((1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082F03AtanH6_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 6 0 = q11EdgeS002G019082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082F03AtanH5_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 5 1 = q11EdgeS002G019082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1055514019045121109049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH6)) = q11EdgeS002G019082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F03AtanDown ^ 2) 5 0 q11EdgeS002G019082F03AtanH6 q11EdgeS002G019082F03AtanH5 q11EdgeS002G019082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_664d7f7ff05a9103 : q11EdgeS002G019082F03AtanH4 = N3.frac (13288684389589514831786495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanH4_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 4 2 = q11EdgeS002G019082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH4 = N3.frac (13288684389589514831786495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_664d7f7ff05a9103
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1055514019045121109049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1055514019045121109049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH5) = N3.frac (-1055514019045121109049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1055514019045121109049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288684389589514831786495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH5)) = N3.frac (13288684389589514831786495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288684389589514831786495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288684389589514831786495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH5)) = q11EdgeS002G019082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F03AtanDown ^ 2) 4 1 q11EdgeS002G019082F03AtanH5 q11EdgeS002G019082F03AtanH4 q11EdgeS002G019082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da37326364df21e9 : q11EdgeS002G019082F03AtanH3 = N3.frac (144590477347084244367000062045406900821610658301839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanH3_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 3 3 = q11EdgeS002G019082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH3 = N3.frac (144590477347084244367000062045406900821610658301839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da37326364df21e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F03AtanH4 = N3.frac (13288684389589514831786495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_664d7f7ff05a9103
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1055514019045121109049 : Int) * (13288684389589514831786495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14026392667877790737819484786445446332380493255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH4) = N3.frac (-14026392667877790737819484786445446332380493255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14026392667877790737819484786445446332380493255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144590477347084244367000062045406900821610658301839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH4)) = N3.frac (144590477347084244367000062045406900821610658301839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144590477347084244367000062045406900821610658301839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144590477347084244367000062045406900821610658301839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH4)) = q11EdgeS002G019082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F03AtanDown ^ 2) 3 2 q11EdgeS002G019082F03AtanH4 q11EdgeS002G019082F03AtanH3 q11EdgeS002G019082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d91ad3f5c8c5bb41 : q11EdgeS002G019082F03AtanH2 = N3.frac (1223661929512118973244229092520467181607680874341009143877323102722404299213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanH2_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 2 4 = q11EdgeS002G019082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH2 = N3.frac (1223661929512118973244229092520467181607680874341009143877323102722404299213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d91ad3f5c8c5bb41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F03AtanH3 = N3.frac (144590477347084244367000062045406900821610658301839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da37326364df21e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1055514019045121109049 : Int) * (144590477347084244367000062045406900821610658301839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-152617275860273431399215098875069972153093238758958820189998954676241111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH3) = N3.frac (-152617275860273431399215098875069972153093238758958820189998954676241111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-152617275860273431399215098875069972153093238758958820189998954676241111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223661929512118973244229092520467181607680874341009143877323102722404299213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH3)) = N3.frac (1223661929512118973244229092520467181607680874341009143877323102722404299213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223661929512118973244229092520467181607680874341009143877323102722404299213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223661929512118973244229092520467181607680874341009143877323102722404299213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH3)) = q11EdgeS002G019082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F03AtanDown ^ 2) 2 3 q11EdgeS002G019082F03AtanH3 q11EdgeS002G019082F03AtanH2 q11EdgeS002G019082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de5348daee0f8fad : q11EdgeS002G019082F03AtanH1 = N3.frac (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanH1_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 1 5 = q11EdgeS002G019082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH1 = N3.frac (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de5348daee0f8fad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F03AtanH2 = N3.frac (1223661929512118973244229092520467181607680874341009143877323102722404299213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d91ad3f5c8c5bb41
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1055514019045121109049 : Int) * (1223661929512118973244229092520467181607680874341009143877323102722404299213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1291592321171844390015795789561815928809880430910858393836834890709669629601336800207256197878437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH2) = N3.frac (-1291592321171844390015795789561815928809880430910858393836834890709669629601336800207256197878437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1291592321171844390015795789561815928809880430910858393836834890709669629601336800207256197878437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH2)) = N3.frac (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH2)) = q11EdgeS002G019082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F03AtanDown ^ 2) 1 4 q11EdgeS002G019082F03AtanH2 q11EdgeS002G019082F03AtanH1 q11EdgeS002G019082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6e6ff3162474707a : q11EdgeS002G019082F03AtanH0 = N3.frac (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanH0_exact : hsum (-q11EdgeS002G019082F03AtanDown ^ 2) 0 6 = q11EdgeS002G019082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge8 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (-1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F03AtanH0 = N3.frac (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e6ff3162474707a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F03AtanH1 = N3.frac (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de5348daee0f8fad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1055514019045121109049 : Int) * (2465773434167479300776234274836270876437313842891023090894996222143954113647038498476313954213866843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2602658427552806427874830915177757576823460350710469204210102875732431966594968735112379681303711559257416295890968362307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH1) = N3.frac (-2602658427552806427874830915177757576823460350710469204210102875732431966594968735112379681303711559257416295890968362307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2602658427552806427874830915177757576823460350710469204210102875732431966594968735112379681303711559257416295890968362307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH1)) = N3.frac (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F03AtanDown ^ 2)) * q11EdgeS002G019082F03AtanH1)) = q11EdgeS002G019082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F03AtanDown ^ 2) 0 5 q11EdgeS002G019082F03AtanH1 q11EdgeS002G019082F03AtanH0 q11EdgeS002G019082F03AtanH1_exact hBridge33
theorem q11EdgeS002G019082F03AtanP0_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_733ace4081fa6bcb : q11EdgeS002G019082F03AtanP1 = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanP1_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP1 = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_733ace4081fa6bcb
  have hBridge2 : q11EdgeS002G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge10 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1055514019045121109049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03AtanP0 * (q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1055514019045121109049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1055514019045121109049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F03AtanP0 * (q11EdgeS002G019082F03AtanDown ^ 2)) = q11EdgeS002G019082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03AtanDown ^ 2) 0 q11EdgeS002G019082F03AtanP0 q11EdgeS002G019082F03AtanP1 q11EdgeS002G019082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_86707e7326318652 : q11EdgeS002G019082F03AtanP2 = N3.frac (1114109844400784287310130430343811749684401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanP2_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP2 = N3.frac (1114109844400784287310130430343811749684401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86707e7326318652
  have hBridge2 : q11EdgeS002G019082F03AtanP1 = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_733ace4081fa6bcb
  have hBridge3 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge10 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1055514019045121109049 : Int) * (1055514019045121109049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1114109844400784287310130430343811749684401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03AtanP1 * (q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (1114109844400784287310130430343811749684401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1114109844400784287310130430343811749684401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1114109844400784287310130430343811749684401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F03AtanP1 * (q11EdgeS002G019082F03AtanDown ^ 2)) = q11EdgeS002G019082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03AtanDown ^ 2) 1 q11EdgeS002G019082F03AtanP1 q11EdgeS002G019082F03AtanP2 q11EdgeS002G019082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fda67f6e0ea30b42 : q11EdgeS002G019082F03AtanP3 = N3.frac (1175958559521206341632538679835242433718760509637456348855244649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanP3_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP3 = N3.frac (1175958559521206341632538679835242433718760509637456348855244649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fda67f6e0ea30b42
  have hBridge2 : q11EdgeS002G019082F03AtanP2 = N3.frac (1114109844400784287310130430343811749684401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86707e7326318652
  have hBridge3 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge10 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1114109844400784287310130430343811749684401 : Int) * (1055514019045121109049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1175958559521206341632538679835242433718760509637456348855244649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03AtanP2 * (q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (1175958559521206341632538679835242433718760509637456348855244649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1175958559521206341632538679835242433718760509637456348855244649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1175958559521206341632538679835242433718760509637456348855244649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F03AtanP2 * (q11EdgeS002G019082F03AtanDown ^ 2)) = q11EdgeS002G019082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03AtanDown ^ 2) 2 q11EdgeS002G019082F03AtanP2 q11EdgeS002G019082F03AtanP3 q11EdgeS002G019082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd07934b5fd878e1 : q11EdgeS002G019082F03AtanP4 = N3.frac (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanP4_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP4 = N3.frac (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd07934b5fd878e1
  have hBridge2 : q11EdgeS002G019082F03AtanP3 = N3.frac (1175958559521206341632538679835242433718760509637456348855244649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fda67f6e0ea30b42
  have hBridge3 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge10 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1175958559521206341632538679835242433718760509637456348855244649 : Int) * (1055514019045121109049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03AtanP3 * (q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F03AtanP3 * (q11EdgeS002G019082F03AtanDown ^ 2)) = q11EdgeS002G019082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03AtanDown ^ 2) 3 q11EdgeS002G019082F03AtanP3 q11EdgeS002G019082F03AtanP4 q11EdgeS002G019082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8db6cb765e2866a0 : q11EdgeS002G019082F03AtanP5 = N3.frac (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanP5_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP5 = N3.frac (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8db6cb765e2866a0
  have hBridge2 : q11EdgeS002G019082F03AtanP4 = N3.frac (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd07934b5fd878e1
  have hBridge3 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge10 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1241240745390739775786109231694683125513386492431096131269731812065909211123102728801 : Int) * (1055514019045121109049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03AtanP4 * (q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F03AtanP4 * (q11EdgeS002G019082F03AtanDown ^ 2)) = q11EdgeS002G019082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03AtanDown ^ 2) 4 q11EdgeS002G019082F03AtanP4 q11EdgeS002G019082F03AtanP5 q11EdgeS002G019082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_068419df75c20169 : q11EdgeS002G019082F03AtanP6 = N3.frac (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanP6_exact : (q11EdgeS002G019082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G019082F03AtanP6 = N3.frac (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_068419df75c20169
  have hBridge2 : q11EdgeS002G019082F03AtanP5 = N3.frac (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8db6cb765e2866a0
  have hBridge3 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32488675243 : Int) * (32488675243 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1055514019045121109049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F03AtanDown ^ 2) = (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanDown) := pow_two q11EdgeS002G019082F03AtanDown
  have hBridge10 : (q11EdgeS002G019082F03AtanDown ^ 2) = N3.frac (1055514019045121109049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1310147007769941625151992653057084011084837419306049024126133299663464112246875928517029643208459394020249 : Int) * (1055514019045121109049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F03AtanP5 * (q11EdgeS002G019082F03AtanDown ^ 2)) = N3.frac (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F03AtanP5 * (q11EdgeS002G019082F03AtanDown ^ 2)) = q11EdgeS002G019082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F03AtanDown ^ 2) 5 q11EdgeS002G019082F03AtanP5 q11EdgeS002G019082F03AtanP6 q11EdgeS002G019082F03AtanP5_exact hBridge19
def q11EdgeS002G019082F03AtanSeries : QI := ⟨((4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Rat) / (45045 * 2 ^ 520)), ((4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082F03AtanShifted : QI := ⟨((4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Rat) / (45045 * 2 ^ 520)), ((4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082F03AtanPositive : QI := ⟨((4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G019082F03AtanValue : QI := ⟨((206863965 : Rat) / 134217728), ((847314800641 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e84cd37e48b8b2f5 : q11EdgeS002G019082F03AtanSeries.lo = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f1305a77678c760 : q11EdgeS002G019082F03AtanSeries.hi = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanSeries_exact : atser q11EdgeS002G019082F03AtanRatio = q11EdgeS002G019082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082F03AtanRatio q11EdgeS002G019082F03AtanDown q11EdgeS002G019082F03AtanUp q11EdgeS002G019082F03AtanH0 q11EdgeS002G019082F03AtanP6 q11EdgeS002G019082F03AtanSeries
    q11EdgeS002G019082F03AtanDown_exact q11EdgeS002G019082F03AtanUp_exact q11EdgeS002G019082F03AtanH0_exact q11EdgeS002G019082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03AtanDown = N3.frac (32488675243) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F03AtanUp = N3.frac (8122168811) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G019082F03AtanH0 = N3.frac (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e6ff3162474707a
  have hBridge7 : q11EdgeS002G019082F03AtanP6 = N3.frac (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_068419df75c20169
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32488675243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32488675243 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32488675243 : Int) * (8944893169143585456729885100075258386975607111802549002754024567537611578321759770656608769434373874366147074589679096185533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (290607729255635016340315065789049624593762520418114206890069016785972982755972312149124723181859237605325434779518581635557541711859519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanH0) = N3.frac (290607729255635016340315065789049624593762520418114206890069016785972982755972312149124723181859237605325434779518581635557541711859519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32488675243 : Int) * (1382878533711190598167379837459602722659032805299429270453346897980449645124792490713155933825287053165392047927607113643133201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) = N3.frac (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) / (13 : Rat)) = N3.frac (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((290607729255635016340315065789049624593762520418114206890069016785972982755972312149124723181859237605325434779518581635557541711859519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanH0) - ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) / (13 : Rat))) = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((290607729255635016340315065789049624593762520418114206890069016785972982755972312149124723181859237605325434779518581635557541711859519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44927891582258898898734914495451158988267914231856406941007202750908281083573981438544816601668149771542897411894718689248349164280042843 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4567201434597292546924642455280552813154284435270775751156096646996751024436796250693672440428677447800141481202413759855458766124771795878248504512208726412467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanH0) + ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) / (13 : Rat))) = N3.frac (4567201434597292546924642455280552813154284435270775751156096646996751024436796250693672440428677447800141481202413759855458766124771795878248504512208726412467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8122168811 : Int) * 1099511627776 - (32488675243 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082F03AtanUp - q11EdgeS002G019082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4567201434597292546924642455280552813154284435270775751156096646996751024436796250693672440428677447800141481202413759855458766124771795878248504512208726412467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanH0) + ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F03AtanUp - q11EdgeS002G019082F03AtanDown)) = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082F03AtanSeries.lo = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e84cd37e48b8b2f5
  have hBridge52 : q11EdgeS002G019082F03AtanSeries.hi = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1305a77678c760
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanH0) - ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) / (13 : Rat))) = q11EdgeS002G019082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanH0) + ((q11EdgeS002G019082F03AtanDown * q11EdgeS002G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F03AtanUp - q11EdgeS002G019082F03AtanDown)) = q11EdgeS002G019082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45e4fa3aaaa7a58e : q11EdgeS002G019082F03AtanShifted.lo = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ad1ac8dac596906 : q11EdgeS002G019082F03AtanShifted.hi = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanShifted_exact : atanS q11EdgeS002G019082F03AtanReduced = q11EdgeS002G019082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082F03AtanReduced q11EdgeS002G019082F03AtanRatio q11EdgeS002G019082F03AtanIndex q11EdgeS002G019082F03AtanSeries q11EdgeS002G019082F03AtanShifted
    q11EdgeS002G019082F03AtanIndex_exact q11EdgeS002G019082F03AtanRatio_exact q11EdgeS002G019082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03AtanSeries.lo = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e84cd37e48b8b2f5
  have hBridge5 : q11EdgeS002G019082F03AtanSeries.hi = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1305a77678c760
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082F03AtanSeries.lo) = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082F03AtanSeries.hi) = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082F03AtanShifted.lo = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e4fa3aaaa7a58e
  have hBridge17 : q11EdgeS002G019082F03AtanShifted.hi = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ad1ac8dac596906
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082F03AtanSeries.lo) = q11EdgeS002G019082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082F03AtanSeries.hi) = q11EdgeS002G019082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a8c7155c6ee8fd79 : q11EdgeS002G019082F03AtanPositive.lo = N3.frac (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4774340160d5384e : q11EdgeS002G019082F03AtanPositive.hi = N3.frac (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F03AtanPositive_exact : atanP q11EdgeS002G019082F03AtanMagnitude = q11EdgeS002G019082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082F03AtanMagnitude q11EdgeS002G019082F03AtanReduced q11EdgeS002G019082F03AtanShifted q11EdgeS002G019082F03AtanPositive
    q11EdgeS002G019082F03AtanReduced_exact q11EdgeS002G019082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03AtanMagnitude = N3.frac (7407481805322182188221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (7407481805322182188221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7188603473647182188220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082F03AtanShifted.lo = N3.frac (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e4fa3aaaa7a58e
  have hBridge24 : q11EdgeS002G019082F03AtanShifted.hi = N3.frac (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ad1ac8dac596906
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4567201434737911710373626325343136860370317611513221354492440272487201749683121120668808782786996636212636477043308163967822527453097249942722045323830567390387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F03AtanShifted.hi) = N3.frac (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4567201434597292546613292166615498643786051477817299219367400001369986124335616335629878052519509756431025902152853481938666487060341395361757444803748029510477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F03AtanShifted.lo) = N3.frac (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082F03AtanPositive.lo = N3.frac (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c7155c6ee8fd79
  have hBridge46 : q11EdgeS002G019082F03AtanPositive.hi = N3.frac (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4774340160d5384e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F03AtanShifted.hi) = q11EdgeS002G019082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F03AtanShifted.lo) = q11EdgeS002G019082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082F03AtanValue_exact : atanI q11EdgeS002G019082F03AtanArgument = q11EdgeS002G019082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082F03AtanArgument q11EdgeS002G019082F03AtanMagnitude q11EdgeS002G019082F03AtanPositive q11EdgeS002G019082F03AtanValue
    q11EdgeS002G019082F03AtanMagnitude_exact q11EdgeS002G019082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03AtanArgument = N3.frac (7407481805322182188221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (7407481805322182188221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7407481805322182188221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F03AtanPositive.lo = N3.frac (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c7155c6ee8fd79
  have hBridge10 : q11EdgeS002G019082F03AtanPositive.hi = N3.frac (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4774340160d5384e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694629601280 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112055712514763417982036803573313281344532826141127670803802036214436271172059795071606438749170479425057637194744295424079441894937695334243721784882509760112748749737951232 rfl
  have hInt13 : (4545162141568832942544169029121069787280312572698623978979968111748570638675320741275566236865359767122503279074324415193084384362143386207452209524891869913322476042376468057 : Int) * 1099511627776 < ((1694629601280 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2836941886138870792712845794298670794887439993139069398041695157303370666008911511422731587427236575752176176535774572548124384527250455267499948720386328639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G019082F03AtanPositive.lo) = N3.frac (1694629601280) 1099511627776 := root129_rdn_cert (1694629601280 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694629601282 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112055735256537973742856102658654679536469208701255684011201453026215664994742982704248551132100244218473089557766905228318772600533591389000654438214919865878453218101428223 rfl
  have hInt17 : (4545162141571515040256369121155010989503378243426019523581499990293465879568931481962678333880890456780692333991172459266218555299859469594954307615897207217080210203008280999 : Int) * 1099511627776 ≤ (1694629601282 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2836941863397096236952026495213329396695503610578941384834295740491591272186228323790089475044306810958760724172751962743885053821654559212743016067053918534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G019082F03AtanPositive.hi) = N3.frac (1694629601282) 1099511627776 := root129_rup_cert (1694629601282 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082F03AtanValue.lo = N3.frac (206863965) (134217728) := rfl
  have hBridge20 : q11EdgeS002G019082F03AtanValue.hi = N3.frac (847314800641) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694629601280 : Int) * 134217728 = (206863965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082F03AtanPositive.lo) = q11EdgeS002G019082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694629601282 : Int) * 549755813888 = (847314800641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082F03AtanPositive.hi) = q11EdgeS002G019082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082F03 : EV := ⟨⟨((5308538302917 : Rat) / 1099511627776), ((5308538302925 : Rat) / 1099511627776)⟩, ⟨((3900965283079 : Rat) / 2199023255552), ((3900965283081 : Rat) / 2199023255552)⟩, ⟨((206863965 : Rat) / 134217728), ((847314800641 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G019082F03AtU_exact : edge q11EdgeS002G019082F03U q11EdgeS002G019082Y = q11EdgeS002G019082F03 := by
  refine q11Edge082_exact q11EdgeS002G019082F03U q11EdgeS002G019082Y q11EdgeS002G019082F03LogArgument q11EdgeS002G019082F03AtanArgument q11EdgeS002G019082F03LogValue q11EdgeS002G019082F03AtanValue q11EdgeS002G019082F03
    q11EdgeS002G019082F03LogArgument_exact q11EdgeS002G019082F03AtanArgument_exact q11EdgeS002G019082F03LogValue_exact q11EdgeS002G019082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F03U = N3.frac (7407481805322182188221) (1257308437913362645000) := rfl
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
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (7407481805322182188221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7407481805322182188221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082F03LogValue.lo = N3.frac (3900965283079) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082F03LogValue.hi = N3.frac (3900965283081) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3900965283079 : Int) * (2199023255552 : Int) = (3900965283079 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) = N3.frac (3900965283079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3900965283081 : Int) * (2199023255552 : Int) = (3900965283081 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) = N3.frac (3900965283081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082F03AtanValue.lo = N3.frac (206863965) (134217728) := rfl
  have hBridge37 : q11EdgeS002G019082F03AtanValue.hi = N3.frac (847314800641) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3900965283079 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701942027527 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) - (1 : Rat)) = N3.frac (1701942027527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7407481805322182188221 : Int) * (1701942027527 : Int) * (2764850494373242389331485655040000 : Int) = (12607104602619397052888934277159467 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) - (1 : Rat))) = N3.frac (12607104602619397052888934277159467) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (527353381037376859537408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (206863965 : Int) * (527353381037376859537408 : Int) = (141493873571486223046875 : Int) * 251461687582672529 * 134217728 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.lo) = N3.frac (141493873571486223046875) (527353381037376859537408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (527353381037376859537408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (74725689037114659171121233920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12607104602619397052888934277159467 : Int) * 527353381037376859537408 + (141493873571486223046875 : Int) * 2764850494373242389331485655040000) * (74725689037114659171121233920000 : Int) = (360782162229455965999376602085391 : Int) * 2764850494373242389331485655040000 * 527353381037376859537408 := rfl
  have hBridge57 : ((q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.lo)) = N3.frac (360782162229455965999376602085391) (74725689037114659171121233920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3900965283081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701942027529 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) - (1 : Rat)) = N3.frac (1701942027529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7407481805322182188221 : Int) * (1701942027529 : Int) * (2764850494373242389331485655040000 : Int) = (12607104602634212016499578641535909 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) - (1 : Rat))) = N3.frac (12607104602634212016499578641535909) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (847314800641 : Int) * (2160039448729095616665223168 : Int) = (579558906149491564386484375 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.hi) = N3.frac (579558906149491564386484375) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12607104602634212016499578641535909 : Int) * 2160039448729095616665223168 + (579558906149491564386484375 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (13348940002505561218914278641535909 : Int) * 2764850494373242389331485655040000 * 2160039448729095616665223168 := rfl
  have hBridge77 : ((q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.hi)) = N3.frac (13348940002505561218914278641535909) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (74725689037114659171121233920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5308538302917 : Int) * 74725689037114659171121233920000 ≤ (360782162229455965999376602085391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65909768282293350416319214780416 rfl
  have hInt80 : (360782162229455965999376602085391 : Int) * 1099511627776 < ((5308538302917 : Int)+1) * 74725689037114659171121233920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8815920754821308754802019139583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.lo))) = N3.frac (5308538302917) 1099511627776 := root129_rdn_cert (5308538302917 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5308538302925 : Int)-1) * 2764850494373242389331485655040000 < (13348940002505561218914278641535909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336569803793446478285222008848383 rfl
  have hInt84 : (13348940002505561218914278641535909 : Int) * 1099511627776 ≤ (5308538302925 : Int) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2428280690579795911046263646191616 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.hi))) = N3.frac (5308538302925) 1099511627776 := root129_rup_cert (5308538302925 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082F03.g.lo = N3.frac (5308538302917) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5308538302917 : Int) * 1099511627776 = (5308538302917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.lo))) = q11EdgeS002G019082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082F03.g.hi = N3.frac (5308538302925) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5308538302925 : Int) * 1099511627776 = (5308538302925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F03AtanValue.hi))) = q11EdgeS002G019082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082F03.l.lo = N3.frac (3900965283079) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3900965283079 : Int) * 2199023255552 = (3900965283079 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.lo) = q11EdgeS002G019082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082F03.l.hi = N3.frac (3900965283081) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3900965283081 : Int) * 2199023255552 = (3900965283081 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F03LogValue.hi) = q11EdgeS002G019082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082F03.a.lo = N3.frac (206863965) (134217728) := rfl
  have hInt107 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206863965 : Int) * 134217728 = (206863965 : Int) * 134217728 := rfl
  have hBridge110 : q11EdgeS002G019082F03AtanValue.lo = q11EdgeS002G019082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082F03.a.hi = N3.frac (847314800641) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847314800641 : Int) * 549755813888 = (847314800641 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G019082F03AtanValue.hi = q11EdgeS002G019082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082F03_exact : edge (q11EdgeS002G019082X + frequencyEdge 3) q11EdgeS002G019082Y = q11EdgeS002G019082F03 := by
  rw [q11EdgeS002G019082F03U_exact]
  exact q11EdgeS002G019082F03AtU_exact

end Li2Lean.P0.Q11Data
end
