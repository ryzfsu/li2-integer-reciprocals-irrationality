/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082F02U : Rat := ((25894943397331881029549 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082F02LogArgument : Rat := ((685756646342638537940131523893680504211143401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082F02AtanArgument : Rat := ((25894943397331881029549 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082F02U_exact : q11EdgeS004G013082X + frequencyEdge 2 = q11EdgeS004G013082F02U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 2 + (5 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (25894943397331881029549 : Int) * 5580025277611661005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G013082X + frequencyEdge 2) = N3.frac (25894943397331881029549) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082F02U = N3.frac (25894943397331881029549) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25894943397331881029549 : Int) * 5580025277611661005000 = (25894943397331881029549 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X + frequencyEdge 2) = q11EdgeS004G013082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082F02LogArgument_exact : q11EdgeS004G013082F02U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082F02LogArgument := by
  have hBridge1 : q11EdgeS004G013082F02U = N3.frac (25894943397331881029549) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25894943397331881029549 : Int) * (25894943397331881029549 : Int) * (31136682098785094467084575955037610025000000 : Int) = (670548093551021980558529023893680504211143401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082F02U * q11EdgeS004G013082F02U) = N3.frac (670548093551021980558529023893680504211143401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02U ^ 2) = (q11EdgeS004G013082F02U * q11EdgeS004G013082F02U) := pow_two q11EdgeS004G013082F02U
  have hBridge8 : (q11EdgeS004G013082F02U ^ 2) = N3.frac (670548093551021980558529023893680504211143401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((670548093551021980558529023893680504211143401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (685756646342638537940131523893680504211143401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082F02U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (685756646342638537940131523893680504211143401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082F02LogArgument = N3.frac (685756646342638537940131523893680504211143401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (685756646342638537940131523893680504211143401 : Int) * 31136682098785094467084575955037610025000000 = (685756646342638537940131523893680504211143401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082F02U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082F02AtanArgument_exact : q11EdgeS004G013082F02U / q11EdgeS004G013082Y = q11EdgeS004G013082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G013082F02U = N3.frac (25894943397331881029549) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25894943397331881029549 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (25894943397331881029549 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082F02U / q11EdgeS004G013082Y) = N3.frac (25894943397331881029549) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082F02AtanArgument = N3.frac (25894943397331881029549) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25894943397331881029549 : Int) * 3899814456050000000000 = (25894943397331881029549 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082F02U / q11EdgeS004G013082Y) = q11EdgeS004G013082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082F02LogK : Int := 5
def q11EdgeS004G013082F02LogDown : Rat := ((378370740943 : Rat) / 549755813888)
def q11EdgeS004G013082F02LogUp : Rat := ((756741481887 : Rat) / 1099511627776)
def q11EdgeS004G013082F02LogY : Rat := ((-171385072945 : Rat) / 928126554831)
theorem q11EdgeS004G013082F02LogK_exact : logRed q11EdgeS004G013082F02LogArgument = q11EdgeS004G013082F02LogK := by
  have hBridge1 : q11EdgeS004G013082F02LogArgument = N3.frac (685756646342638537940131523893680504211143401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13382566445936844910869334987116612773416601 : Int) * 685756646342638537940131523893680504211143401 + (-294738657648473525724938505186744692250460701 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082F02LogArgument.num = (685756646342638537940131523893680504211143401 : Int) ∧ q11EdgeS004G013082F02LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (13382566445936844910869334987116612773416601) (-294738657648473525724938505186744692250460701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 685756646342638537940131523893680504211143401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (685756646342638537940131523893680504211143401 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 685756646342638537940131523893680504211143401 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (498186913580561511473353215280601760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (685756646342638537940131523893680504211143401 : Int) * 1 * (498186913580561511473353215280601760400000000 : Int) = (685756646342638537940131523893680504211143401 : Int) * 31136682098785094467084575955037610025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082F02LogArgument / pow2z (4 : Int)) = N3.frac (685756646342638537940131523893680504211143401) (498186913580561511473353215280601760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (498186913580561511473353215280601760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498186913580561511473353215280601760399999999 rfl
  have hInt41 : (4 : Int) * 498186913580561511473353215280601760400000000 < (685756646342638537940131523893680504211143401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64522284705669567926981710558634471033430202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G013082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G013082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 685756646342638537940131523893680504211143401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G013082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G013082F02LogDown_exact : rdn (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK) = q11EdgeS004G013082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogArgument = N3.frac (685756646342638537940131523893680504211143401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996373827161123022946706430561203520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (685756646342638537940131523893680504211143401 : Int) * 1 * (996373827161123022946706430561203520800000000 : Int) = (685756646342638537940131523893680504211143401 : Int) * 31136682098785094467084575955037610025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK) = N3.frac (685756646342638537940131523893680504211143401) (996373827161123022946706430561203520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (996373827161123022946706430561203520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (756741481886 : Int) * 996373827161123022946706430561203520800000000 ≤ (685756646342638537940131523893680504211143401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71783012700139205981377795038079402870706176 rfl
  have hInt18 : (685756646342638537940131523893680504211143401 : Int) * 1099511627776 < ((756741481886 : Int)+1) * 996373827161123022946706430561203520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924590814460983816965328635523124117929293823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK)) = N3.frac (756741481886) 1099511627776 := root129_rdn_cert (756741481886 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F02LogDown = N3.frac (378370740943) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (756741481886 : Int) * 549755813888 = (378370740943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK)) = q11EdgeS004G013082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F02LogUp_exact : rup (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK) = q11EdgeS004G013082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogArgument = N3.frac (685756646342638537940131523893680504211143401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (996373827161123022946706430561203520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (685756646342638537940131523893680504211143401 : Int) * 1 * (996373827161123022946706430561203520800000000 : Int) = (685756646342638537940131523893680504211143401 : Int) * 31136682098785094467084575955037610025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK) = N3.frac (685756646342638537940131523893680504211143401) (996373827161123022946706430561203520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (996373827161123022946706430561203520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((756741481887 : Int)-1) * 996373827161123022946706430561203520800000000 < (685756646342638537940131523893680504211143401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71783012700139205981377795038079402870706175 rfl
  have hInt18 : (685756646342638537940131523893680504211143401 : Int) * 1099511627776 ≤ (756741481887 : Int) * 996373827161123022946706430561203520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 924590814460983816965328635523124117929293824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK)) = N3.frac (756741481887) 1099511627776 := root129_rup_cert (756741481887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F02LogUp = N3.frac (756741481887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (756741481887 : Int) * 1099511627776 = (756741481887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082F02LogArgument / pow2z q11EdgeS004G013082F02LogK)) = q11EdgeS004G013082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F02LogY_exact : logCoordinate q11EdgeS004G013082F02LogDown = q11EdgeS004G013082F02LogY := by
  have hBridge1 : q11EdgeS004G013082F02LogDown = N3.frac (378370740943) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((378370740943 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-171385072945 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082F02LogDown - (1 : Rat)) = N3.frac (-171385072945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((378370740943 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (928126554831 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082F02LogDown + (1 : Rat)) = N3.frac (928126554831) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-171385072945 : Int) * 549755813888 * (928126554831 : Int) = (-171385072945 : Int) * 549755813888 * (928126554831 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082F02LogDown - (1 : Rat)) / (q11EdgeS004G013082F02LogDown + (1 : Rat))) = N3.frac (-171385072945) (928126554831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082F02LogDown = ((q11EdgeS004G013082F02LogDown - (1 : Rat)) / (q11EdgeS004G013082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082F02LogDown = N3.frac (-171385072945) (928126554831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt23 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-171385072945 : Int) * 928126554831 = (-171385072945 : Int) * 928126554831 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082F02LogDown = q11EdgeS004G013082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082F02LogH0 : Rat := ((5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236 : Rat) / 5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811)
def q11EdgeS004G013082F02LogH1 : Rat := ((2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097 : Rat) / 6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251)
def q11EdgeS004G013082F02LogH2 : Rat := ((7207226004409551215733077985390307050980539125819497195173231195678176416 : Rat) / 35156520101990482817411082480085518649344320617027871047590408991742386455)
def q11EdgeS004G013082F02LogH3 : Rat := ((1197854648552245491283659464235260010230521289233 : Rat) / 8162467767829117828196647515714635745214851257931)
def q11EdgeS004G013082F02LogH4 : Rat := ((1082218167629148942509044 : Rat) / 9475607919607073743824171)
def q11EdgeS004G013082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F02LogP1 : Rat := ((29372843228362970973025 : Rat) / 861418901782461249438561)
def q11EdgeS004G013082F02LogP2 : Rat := ((862763919317988438958087631776658715277650625 : Rat) / 742042524348101620745149774155875976837713750721)
def q11EdgeS004G013082F02LogP3 : Rat := ((25341829345215273357118068528935905438409512023648892780392249390625 : Rat) / 639209456399826960316565136001554884533533102127779473592552890758952481)
def q11EdgeS004G013082F02LogP4 : Rat := ((744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625 : Rat) / 550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841)
def q11EdgeS004G013082F02LogP5 : Rat := ((21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625 : Rat) / 474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801)
def q11EdgeS004G013082F02LogP6 : Rat := ((642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625 : Rat) / 408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361)
theorem q11EdgeS004G013082F02LogH6_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 6 0 = q11EdgeS004G013082F02LogH6 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082F02LogH5_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 5 1 = q11EdgeS004G013082F02LogH5 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29372843228362970973025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 861418901782461249438561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH6)) = q11EdgeS004G013082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 5 0 q11EdgeS004G013082F02LogH6 q11EdgeS004G013082F02LogH5 q11EdgeS004G013082F02LogH6_exact hBridge32
theorem q11EdgeS004G013082F02LogH4_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 4 2 = q11EdgeS004G013082F02LogH4 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH4 = N3.frac (1082218167629148942509044) (9475607919607073743824171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9475607919607073743824171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29372843228362970973025 : Int) * (1 : Int) * (9475607919607073743824171 : Int) = (29372843228362970973025 : Int) * 861418901782461249438561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH5) = N3.frac (29372843228362970973025) (9475607919607073743824171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9475607919607073743824171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9475607919607073743824171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9475607919607073743824171 + (29372843228362970973025 : Int) * 9) * (9475607919607073743824171 : Int) = (1082218167629148942509044 : Int) * 9 * 9475607919607073743824171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH5)) = N3.frac (1082218167629148942509044) (9475607919607073743824171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9475607919607073743824171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9475607919607073743824171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1082218167629148942509044 : Int) * 9475607919607073743824171 = (1082218167629148942509044 : Int) * 9475607919607073743824171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH5)) = q11EdgeS004G013082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 4 1 q11EdgeS004G013082F02LogH5 q11EdgeS004G013082F02LogH4 q11EdgeS004G013082F02LogH5_exact hBridge32
theorem q11EdgeS004G013082F02LogH3_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 3 3 = q11EdgeS004G013082F02LogH3 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH3 = N3.frac (1197854648552245491283659464235260010230521289233) (8162467767829117828196647515714635745214851257931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F02LogH4 = N3.frac (1082218167629148942509044) (9475607919607073743824171) := rfl
  have hInt19 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9475607919607073743824171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8162467767829117828196647515714635745214851257931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29372843228362970973025 : Int) * (1082218167629148942509044 : Int) * (8162467767829117828196647515714635745214851257931 : Int) = (31787824576657230112709819133169189485542538100 : Int) * 861418901782461249438561 * 9475607919607073743824171 := rfl
  have hBridge23 : ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH4) = N3.frac (31787824576657230112709819133169189485542538100) (8162467767829117828196647515714635745214851257931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8162467767829117828196647515714635745214851257931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8162467767829117828196647515714635745214851257931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8162467767829117828196647515714635745214851257931 + (31787824576657230112709819133169189485542538100 : Int) * 7) * (8162467767829117828196647515714635745214851257931 : Int) = (1197854648552245491283659464235260010230521289233 : Int) * 7 * 8162467767829117828196647515714635745214851257931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH4)) = N3.frac (1197854648552245491283659464235260010230521289233) (8162467767829117828196647515714635745214851257931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8162467767829117828196647515714635745214851257931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8162467767829117828196647515714635745214851257931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1197854648552245491283659464235260010230521289233 : Int) * 8162467767829117828196647515714635745214851257931 = (1197854648552245491283659464235260010230521289233 : Int) * 8162467767829117828196647515714635745214851257931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH4)) = q11EdgeS004G013082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 3 2 q11EdgeS004G013082F02LogH4 q11EdgeS004G013082F02LogH3 q11EdgeS004G013082F02LogH4_exact hBridge32
theorem q11EdgeS004G013082F02LogH2_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 2 4 = q11EdgeS004G013082F02LogH2 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH2 = N3.frac (7207226004409551215733077985390307050980539125819497195173231195678176416) (35156520101990482817411082480085518649344320617027871047590408991742386455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F02LogH3 = N3.frac (1197854648552245491283659464235260010230521289233) (8162467767829117828196647515714635745214851257931) := rfl
  have hInt19 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8162467767829117828196647515714635745214851257931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7031304020398096563482216496017103729868864123405574209518081798348477291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29372843228362970973025 : Int) * (1197854648552245491283659464235260010230521289233 : Int) * (7031304020398096563482216496017103729868864123405574209518081798348477291 : Int) = (35184396802290930450172297874640664222335000482784597131029879465939825 : Int) * 861418901782461249438561 * 8162467767829117828196647515714635745214851257931 := rfl
  have hBridge23 : ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH3) = N3.frac (35184396802290930450172297874640664222335000482784597131029879465939825) (7031304020398096563482216496017103729868864123405574209518081798348477291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7031304020398096563482216496017103729868864123405574209518081798348477291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35156520101990482817411082480085518649344320617027871047590408991742386455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7031304020398096563482216496017103729868864123405574209518081798348477291 + (35184396802290930450172297874640664222335000482784597131029879465939825 : Int) * 5) * (35156520101990482817411082480085518649344320617027871047590408991742386455 : Int) = (7207226004409551215733077985390307050980539125819497195173231195678176416 : Int) * 5 * 7031304020398096563482216496017103729868864123405574209518081798348477291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH3)) = N3.frac (7207226004409551215733077985390307050980539125819497195173231195678176416) (35156520101990482817411082480085518649344320617027871047590408991742386455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35156520101990482817411082480085518649344320617027871047590408991742386455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35156520101990482817411082480085518649344320617027871047590408991742386455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7207226004409551215733077985390307050980539125819497195173231195678176416 : Int) * 35156520101990482817411082480085518649344320617027871047590408991742386455 = (7207226004409551215733077985390307050980539125819497195173231195678176416 : Int) * 35156520101990482817411082480085518649344320617027871047590408991742386455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH3)) = q11EdgeS004G013082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 2 3 q11EdgeS004G013082F02LogH3 q11EdgeS004G013082F02LogH2 q11EdgeS004G013082F02LogH3_exact hBridge32
theorem q11EdgeS004G013082F02LogH1_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 1 5 = q11EdgeS004G013082F02LogH1 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH1 = N3.frac (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097) (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F02LogH2 = N3.frac (7207226004409551215733077985390307050980539125819497195173231195678176416) (35156520101990482817411082480085518649344320617027871047590408991742386455) := rfl
  have hInt19 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35156520101990482817411082480085518649344320617027871047590408991742386455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29372843228362970973025 : Int) * (7207226004409551215733077985390307050980539125819497195173231195678176416 : Int) * (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) = (42339343907780519680239224900829154080853941181262836541289364802060470613724700543294625435680 : Int) * 861418901782461249438561 * 35156520101990482817411082480085518649344320617027871047590408991742386455 := rfl
  have hBridge23 : ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH2) = N3.frac (42339343907780519680239224900829154080853941181262836541289364802060470613724700543294625435680) (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 + (42339343907780519680239224900829154080853941181262836541289364802060470613724700543294625435680 : Int) * 3) * (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) = (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097 : Int) * 3 * 6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH2)) = N3.frac (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097) (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097 : Int) * 6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 = (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097 : Int) * 6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH2)) = q11EdgeS004G013082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 1 4 q11EdgeS004G013082F02LogH2 q11EdgeS004G013082F02LogH1 q11EdgeS004G013082F02LogH2_exact hBridge32
theorem q11EdgeS004G013082F02LogH0_exact : hsum (q11EdgeS004G013082F02LogY ^ 2) 0 6 = q11EdgeS004G013082F02LogH0 := by
  have hBridge1 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt2 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge6 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge8 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F02LogH0 = N3.frac (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236) (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F02LogH1 = N3.frac (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097) (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251) := rfl
  have hInt19 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29372843228362970973025 : Int) * (2061305406357758137410172392840108123389490163130551226515704168378069445932742147519795628175097 : Int) * (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) = (60546400546723458280737644119739507505850941133274716879239057376588161191118493634108236058978592224300972063163758425 : Int) * 861418901782461249438561 * 6056898187349932853189799503817836907925908665847865169923244410728026925957052340929503008218251 := rfl
  have hBridge23 : ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH1) = N3.frac (60546400546723458280737644119739507505850941133274716879239057376588161191118493634108236058978592224300972063163758425) (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 + (60546400546723458280737644119739507505850941133274716879239057376588161191118493634108236058978592224300972063163758425 : Int) * 1) * (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) = (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236 : Int) * 1 * 5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH1)) = N3.frac (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236) (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236 : Int) * 5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 = (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236 : Int) * 5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F02LogY ^ 2) * q11EdgeS004G013082F02LogH1)) = q11EdgeS004G013082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 0 5 q11EdgeS004G013082F02LogH1 q11EdgeS004G013082F02LogH0 q11EdgeS004G013082F02LogH1_exact hBridge32
theorem q11EdgeS004G013082F02LogP0_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F02LogP0 := by
  have hBridge1 : q11EdgeS004G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082F02LogP1_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F02LogP1 := by
  have hBridge1 : q11EdgeS004G013082F02LogP1 = N3.frac (29372843228362970973025) (861418901782461249438561) := rfl
  have hBridge2 : q11EdgeS004G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt4 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge8 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge10 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29372843228362970973025 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 1 * 861418901782461249438561 := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogP0 * (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29372843228362970973025 : Int) * 861418901782461249438561 = (29372843228362970973025 : Int) * 861418901782461249438561 := rfl
  have hBridge19 : (q11EdgeS004G013082F02LogP0 * (q11EdgeS004G013082F02LogY ^ 2)) = q11EdgeS004G013082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 0 q11EdgeS004G013082F02LogP0 q11EdgeS004G013082F02LogP1 q11EdgeS004G013082F02LogP0_exact hBridge19
theorem q11EdgeS004G013082F02LogP2_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F02LogP2 := by
  have hBridge1 : q11EdgeS004G013082F02LogP2 = N3.frac (862763919317988438958087631776658715277650625) (742042524348101620745149774155875976837713750721) := rfl
  have hBridge2 : q11EdgeS004G013082F02LogP1 = N3.frac (29372843228362970973025) (861418901782461249438561) := rfl
  have hBridge3 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt4 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge8 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge10 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge9.trans hBridge8
  have hInt11 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (742042524348101620745149774155875976837713750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29372843228362970973025 : Int) * (29372843228362970973025 : Int) * (742042524348101620745149774155875976837713750721 : Int) = (862763919317988438958087631776658715277650625 : Int) * 861418901782461249438561 * 861418901782461249438561 := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogP1 * (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (862763919317988438958087631776658715277650625) (742042524348101620745149774155875976837713750721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742042524348101620745149774155875976837713750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (742042524348101620745149774155875976837713750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (862763919317988438958087631776658715277650625 : Int) * 742042524348101620745149774155875976837713750721 = (862763919317988438958087631776658715277650625 : Int) * 742042524348101620745149774155875976837713750721 := rfl
  have hBridge19 : (q11EdgeS004G013082F02LogP1 * (q11EdgeS004G013082F02LogY ^ 2)) = q11EdgeS004G013082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 1 q11EdgeS004G013082F02LogP1 q11EdgeS004G013082F02LogP2 q11EdgeS004G013082F02LogP1_exact hBridge19
theorem q11EdgeS004G013082F02LogP3_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F02LogP3 := by
  have hBridge1 : q11EdgeS004G013082F02LogP3 = N3.frac (25341829345215273357118068528935905438409512023648892780392249390625) (639209456399826960316565136001554884533533102127779473592552890758952481) := rfl
  have hBridge2 : q11EdgeS004G013082F02LogP2 = N3.frac (862763919317988438958087631776658715277650625) (742042524348101620745149774155875976837713750721) := rfl
  have hBridge3 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt4 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge8 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge10 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge9.trans hBridge8
  have hInt11 : (742042524348101620745149774155875976837713750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (639209456399826960316565136001554884533533102127779473592552890758952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (862763919317988438958087631776658715277650625 : Int) * (29372843228362970973025 : Int) * (639209456399826960316565136001554884533533102127779473592552890758952481 : Int) = (25341829345215273357118068528935905438409512023648892780392249390625 : Int) * 742042524348101620745149774155875976837713750721 * 861418901782461249438561 := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogP2 * (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (25341829345215273357118068528935905438409512023648892780392249390625) (639209456399826960316565136001554884533533102127779473592552890758952481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (639209456399826960316565136001554884533533102127779473592552890758952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (639209456399826960316565136001554884533533102127779473592552890758952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25341829345215273357118068528935905438409512023648892780392249390625 : Int) * 639209456399826960316565136001554884533533102127779473592552890758952481 = (25341829345215273357118068528935905438409512023648892780392249390625 : Int) * 639209456399826960316565136001554884533533102127779473592552890758952481 := rfl
  have hBridge19 : (q11EdgeS004G013082F02LogP2 * (q11EdgeS004G013082F02LogY ^ 2)) = q11EdgeS004G013082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 2 q11EdgeS004G013082F02LogP2 q11EdgeS004G013082F02LogP3 q11EdgeS004G013082F02LogP2_exact hBridge19
theorem q11EdgeS004G013082F02LogP4_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F02LogP4 := by
  have hBridge1 : q11EdgeS004G013082F02LogP4 = N3.frac (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625) (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841) := rfl
  have hBridge2 : q11EdgeS004G013082F02LogP3 = N3.frac (25341829345215273357118068528935905438409512023648892780392249390625) (639209456399826960316565136001554884533533102127779473592552890758952481) := rfl
  have hBridge3 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt4 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge8 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge10 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge9.trans hBridge8
  have hInt11 : (639209456399826960316565136001554884533533102127779473592552890758952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25341829345215273357118068528935905438409512023648892780392249390625 : Int) * (29372843228362970973025 : Int) * (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 : Int) = (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625 : Int) * 639209456399826960316565136001554884533533102127779473592552890758952481 * 861418901782461249438561 := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogP3 * (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625) (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625 : Int) * 550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 = (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625 : Int) * 550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 := rfl
  have hBridge19 : (q11EdgeS004G013082F02LogP3 * (q11EdgeS004G013082F02LogY ^ 2)) = q11EdgeS004G013082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 3 q11EdgeS004G013082F02LogP3 q11EdgeS004G013082F02LogP4 q11EdgeS004G013082F02LogP3_exact hBridge19
theorem q11EdgeS004G013082F02LogP5_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F02LogP5 := by
  have hBridge1 : q11EdgeS004G013082F02LogP5 = N3.frac (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625) (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801) := rfl
  have hBridge2 : q11EdgeS004G013082F02LogP4 = N3.frac (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625) (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841) := rfl
  have hBridge3 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt4 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge8 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge10 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge9.trans hBridge8
  have hInt11 : (550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (744361580476936464685460571185119435746391702299458845941881849120569530339983619562890625 : Int) * (29372843228362970973025 : Int) * (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 : Int) = (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625 : Int) * 550627107940902986653618136710712446175082605986169560902113128248002447814277485539045728019841 * 861418901782461249438561 := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogP4 * (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625) (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625 : Int) * 474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 = (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625 : Int) * 474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 := rfl
  have hBridge19 : (q11EdgeS004G013082F02LogP4 * (q11EdgeS004G013082F02LogY ^ 2)) = q11EdgeS004G013082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 4 q11EdgeS004G013082F02LogP4 q11EdgeS004G013082F02LogP5 q11EdgeS004G013082F02LogP4_exact hBridge19
theorem q11EdgeS004G013082F02LogP6_exact : (q11EdgeS004G013082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F02LogP6 := by
  have hBridge1 : q11EdgeS004G013082F02LogP6 = N3.frac (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625) (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361) := rfl
  have hBridge2 : q11EdgeS004G013082F02LogP5 = N3.frac (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625) (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801) := rfl
  have hBridge3 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hInt4 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge8 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge10 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge9.trans hBridge8
  have hInt11 : (474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21864016008565541894070732160553832526727917717315758554405120260759706912124807760478451328091241335337900390625 : Int) * (29372843228362970973025 : Int) * (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 : Int) = (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625 : Int) * 474320598614105398564957747209500402660675548000809374017054373626215837908505576411477246502934847364749519167518488801 * 861418901782461249438561 := rfl
  have hBridge15 : (q11EdgeS004G013082F02LogP5 * (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625) (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625 : Int) * 408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 = (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625 : Int) * 408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 := rfl
  have hBridge19 : (q11EdgeS004G013082F02LogP5 * (q11EdgeS004G013082F02LogY ^ 2)) = q11EdgeS004G013082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02LogY ^ 2) 5 q11EdgeS004G013082F02LogP5 q11EdgeS004G013082F02LogP6 q11EdgeS004G013082F02LogP5_exact hBridge19
def q11EdgeS004G013082F02LogPositive : QI := ⟨((849959928965 : Rat) / 274877906944), ((53122495581 : Rat) / 17179869184)⟩
theorem q11EdgeS004G013082F02LogPositive_exact : logPos q11EdgeS004G013082F02LogArgument q11EdgeS004G013082F02LogK = q11EdgeS004G013082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082F02LogArgument q11EdgeS004G013082F02LogK q11EdgeS004G013082F02LogDown q11EdgeS004G013082F02LogUp q11EdgeS004G013082F02LogY q11EdgeS004G013082F02LogH0 q11EdgeS004G013082F02LogP6 q11EdgeS004G013082F02LogPositive
    q11EdgeS004G013082F02LogDown_exact q11EdgeS004G013082F02LogUp_exact q11EdgeS004G013082F02LogY_exact q11EdgeS004G013082F02LogH0_exact q11EdgeS004G013082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F02LogDown = N3.frac (378370740943) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082F02LogUp = N3.frac (756741481887) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082F02LogY = N3.frac (-171385072945) (928126554831) := rfl
  have hBridge7 : q11EdgeS004G013082F02LogH0 = N3.frac (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236) (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811) := rfl
  have hBridge8 : q11EdgeS004G013082F02LogP6 = N3.frac (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625) (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (378370740943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378370740942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (928126554831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928126554830 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-171385072945 : Int) * 1 < (0 : Int) * 928126554831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171385072944 rfl
  have hBridge16 : q11EdgeS004G013082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082F02LogY) = N3.frac (171385072945) (928126554831) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-171385072945) (928126554831))
  have hInt18 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-171385072945 : Int) * (5278072985301882842495272863424243936773281969142177831066837167264962378184679834160357947591261913236545682905867135236 : Int) * (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) = (-904582923594997103806896285515643069585362898208485386653551775082142743327862030059043449675238910044645642904646878540900039790020 : Int) * 928126554831 * 5217526584755159384214535219304504429267431028008903114187598109888374216993561340526249711532283321012244710842703376811 := rfl
  have hBridge22 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0) = N3.frac (-904582923594997103806896285515643069585362898208485386653551775082142743327862030059043449675238910044645642904646878540900039790020) (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-904582923594997103806896285515643069585362898208485386653551775082142743327862030059043449675238910044645642904646878540900039790020 : Int) * (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) = (-1809165847189994207613792571031286139170725796416970773307103550164285486655724060118086899350477820089291285809293757081800079580040 : Int) * 1 * 4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) = N3.frac (-1809165847189994207613792571031286139170725796416970773307103550164285486655724060118086899350477820089291285809293757081800079580040) (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379222049529659204130905791416347007709487653624438055026766778099452786289328525141171011229924589709400535947898069819580378914046374573719779711897998991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171385072945 : Int) * (642208314562013970382269009970902703592636632036718723605727743993439745210160043261779084775314358840895905963975783959445683837890625 : Int) * (379222049529659204130905791416347007709487653624438055026766778099452786289328525141171011229924589709400535947898069819580378914046374573719779711897998991 : Int) = (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * 928126554831 * 408588729150962283756031974940223977832834990782250776640010218597413704246713899010103918600445767821906432479782088455236098554449048416055361 := rfl
  have hBridge32 : ((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) = N3.frac (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625) (379222049529659204130905791416347007709487653624438055026766778099452786289328525141171011229924589709400535947898069819580378914046374573719779711897998991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (928126554831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-171385072945 : Int) * (-171385072945 : Int) * (861418901782461249438561 : Int) = (29372843228362970973025 : Int) * 928126554831 * 928126554831 := rfl
  have hBridge37 : (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) = N3.frac (29372843228362970973025) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082F02LogY ^ 2) = (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogY) := pow_two q11EdgeS004G013082F02LogY
  have hBridge39 : (q11EdgeS004G013082F02LogY ^ 2) = N3.frac (29372843228362970973025) (861418901782461249438561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 861418901782461249438561 - (29372843228362970973025 : Int) * 1) * (861418901782461249438561 : Int) = (832046058554098278465536 : Int) * 1 * 861418901782461249438561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2)) = N3.frac (832046058554098278465536) (861418901782461249438561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (379222049529659204130905791416347007709487653624438055026766778099452786289328525141171011229924589709400535947898069819580378914046374573719779711897998991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (861418901782461249438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (366291256176362057459565298471415623909741854140614065735357031285641736090660522504023969840402332469794914131214010754461422621649529403933579771134345216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (832046058554098278465536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * 861418901782461249438561 * (366291256176362057459565298471415623909741854140614065735357031285641736090660522504023969840402332469794914131214010754461422621649529403933579771134345216 : Int) = (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * 379222049529659204130905791416347007709487653624438055026766778099452786289328525141171011229924589709400535947898069819580378914046374573719779711897998991 * (832046058554098278465536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))) = N3.frac (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625) (366291256176362057459565298471415623909741854140614065735357031285641736090660522504023969840402332469794914131214010754461422621649529403933579771134345216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (366291256176362057459565298471415623909741854140614065735357031285641736090660522504023969840402332469794914131214010754461422621649529403933579771134345216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * (183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 : Int) = (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * 1 * 366291256176362057459565298471415623909741854140614065735357031285641736090660522504023969840402332469794914131214010754461422621649529403933579771134345216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2)))) = N3.frac (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625) (183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G013082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G013082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((756741481887 : Int) * 549755813888 - (378370740943 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G013082F02LogUp - q11EdgeS004G013082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (756741481886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (378370740943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (756741481886 : Int) = (1 : Int) * 1099511627776 * (378370740943 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082F02LogUp - q11EdgeS004G013082F02LogDown) / q11EdgeS004G013082F02LogDown) = N3.frac (1) (756741481886) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2014601908969991316027609141592785931503580197773377361544463672071029548498632873772131834122212828583872027721677059149537824419072411721634688741238898688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1809165847189994207613792571031286139170725796416970773307103550164285486655724060118086899350477820089291285809293757081800079580040 : Int) * 183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 - (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * 4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941) * (2014601908969991316027609141592785931503580197773377361544463672071029548498632873772131834122212828583872027721677059149537824419072411721634688741238898688 : Int) = (-752654657423274476645313198572059043323419344057458866272009892069046540962645405148669781053171713050278895445815535672838930529309596516903220035369797595 : Int) * 4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 * 183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) = N3.frac (-752654657423274476645313198572059043323419344057458866272009892069046540962645405148669781053171713050278895445815535672838930529309596516903220035369797595) (2014601908969991316027609141592785931503580197773377361544463672071029548498632873772131834122212828583872027721677059149537824419072411721634688741238898688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2014601908969991316027609141592785931503580197773377361544463672071029548498632873772131834122212828583872027721677059149537824419072411721634688741238898688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (192127409836768275835762895736006348753316898133599983362623564917662577485907828690732177173825533731829836628120141901925833169848672077334851144908800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-752654657423274476645313198572059043323419344057458866272009892069046540962645405148669781053171713050278895445815535672838930529309596516903220035369797595 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2014601908969991316027609141592785931503580197773377361544463672071029548498632873772131834122212828583872027721677059149537824419072411721634688741238898688) * (192127409836768275835762895736006348753316898133599983362623564917662577485907828690732177173825533731829836628120141901925833169848672077334851144908800000000000000000000 : Int) = (594084120592393006930467650482049512960723012833492186480270052742856679395246596821084966423620948167780252123414123432242020433994211704326584502073615204404068571933973 : Int) * 2014601908969991316027609141592785931503580197773377361544463672071029548498632873772131834122212828583872027721677059149537824419072411721634688741238898688 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogK : Rat) * L2.lo)) = N3.frac (594084120592393006930467650482049512960723012833492186480270052742856679395246596821084966423620948167780252123414123432242020433994211704326584502073615204404068571933973) (192127409836768275835762895736006348753316898133599983362623564917662577485907828690732177173825533731829836628120141901925833169848672077334851144908800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1809165847189994207613792571031286139170725796416970773307103550164285486655724060118086899350477820089291285809293757081800079580040 : Int) * 183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 + (110064918837096270040074243808476092182721742746492162363614942824125956334305493369544364174692590325252850492787850276103159446322292320556640625 : Int) * 4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941) * (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 : Int) = (-250884885000615420743065085896808559845648438679193508616394106689839266277291455264649642307731900402347302763417608277168741485013362899270929661041234615 : Int) * 4842524973847959604923336018087002739855760685179815912966202431157504115997921301491898165285265688766097915040340075874043445423941 * 183145628088181028729782649235707811954870927070307032867678515642820868045330261252011984920201166234897457065607005377230711310824764701966789885567172608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) = N3.frac (-250884885000615420743065085896808559845648438679193508616394106689839266277291455264649642307731900402347302763417608277168741485013362899270929661041234615) (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (756741481886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-250884885000615420743065085896808559845648438679193508616394106689839266277291455264649642307731900402347302763417608277168741485013362899270929661041234615 : Int) * 756741481886 + (1 : Int) * 671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896) * (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 : Int) = (-250884884999728018656974835580884301337492596919178878732658645944218350147365602609579926578925950167515831034610299257920440806758550090166759529822737079 : Int) * 671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 * 756741481886 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogUp - q11EdgeS004G013082F02LogDown) / q11EdgeS004G013082F02LogDown)) = N3.frac (-250884884999728018656974835580884301337492596919178878732658645944218350147365602609579926578925950167515831034610299257920440806758550090166759529822737079) (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (64042469945589425278587631912002116251105632711199994454207854972554192495302609563577392391275177910609945542706713967308611056616224025778283714969600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-250884884999728018656974835580884301337492596919178878732658645944218350147365602609579926578925950167515831034610299257920440806758550090166759529822737079 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896) * (64042469945589425278587631912002116251105632711199994454207854972554192495302609563577392391275177910609945542706713967308611056616224025778283714969600000000000000000000 : Int) = (198028040274524094805262316770328254601609247145869102129583624632332968135317861899151644598167248419964329974435379694711782342071580151332542332854600899452850962084089 : Int) * 671533969656663772009203047197595310501193399257792453848154557357009849499544291257377278040737609527957342573892353049845941473024137240544896247079632896 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogUp - q11EdgeS004G013082F02LogDown) / q11EdgeS004G013082F02LogDown)) + ((q11EdgeS004G013082F02LogK : Rat) * L2.hi)) = N3.frac (198028040274524094805262316770328254601609247145869102129583624632332968135317861899151644598167248419964329974435379694711782342071580151332542332854600899452850962084089) (64042469945589425278587631912002116251105632711199994454207854972554192495302609563577392391275177910609945542706713967308611056616224025778283714969600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (192127409836768275835762895736006348753316898133599983362623564917662577485907828690732177173825533731829836628120141901925833169848672077334851144908800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3399839715860 : Int) * 192127409836768275835762895736006348753316898133599983362623564917662577485907828690732177173825533731829836628120141901925833169848672077334851144908800000000000000000000 ≤ (594084120592393006930467650482049512960723012833492186480270052742856679395246596821084966423620948167780252123414123432242020433994211704326584502073615204404068571933973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59492555115508164993860747439580811340800253016237505557519383097639497627077412819593463931392569264539567746203297595957281781637885203244823161812399564246401624834048 rfl
  have hInt115 : (594084120592393006930467650482049512960723012833492186480270052742856679395246596821084966423620948167780252123414123432242020433994211704326584502073615204404068571933973 : Int) * 1099511627776 < ((3399839715860 : Int)+1) * 192127409836768275835762895736006348753316898133599983362623564917662577485907828690732177173825533731829836628120141901925833169848672077334851144908800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132634854721260110841902148296425537412516645117362477805104181820023079858830415871138713242432964467290268881916844305968551388210786874090027983096400435753598375165951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogK : Rat) * L2.lo))) = N3.frac (3399839715860) 1099511627776 := root129_rdn_cert (3399839715860 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (64042469945589425278587631912002116251105632711199994454207854972554192495302609563577392391275177910609945542706713967308611056616224025778283714969600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3399839717184 : Int)-1) * 64042469945589425278587631912002116251105632711199994454207854972554192495302609563577392391275177910609945542706713967308611056616224025778283714969600000000000000000000 < (198028040274524094805262316770328254601609247145869102129583624632332968135317861899151644598167248419964329974435379694711782342071580151332542332854600899452850962084089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19744345678030177433581896403883190543955934976877110424865274522316617269362700312691792189818397105606931727385619690686847328686228912011192245601069085004353780056063 rfl
  have hInt119 : (198028040274524094805262316770328254601609247145869102129583624632332968135317861899151644598167248419964329974435379694711782342071580151332542332854600899452850962084089 : Int) * 1099511627776 ≤ (3399839717184 : Int) * 64042469945589425278587631912002116251105632711199994454207854972554192495302609563577392391275177910609945542706713967308611056616224025778283714969600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44298124267559247845005735508118925707149697734322884029342580450237575225939909250885600201456780805003013815321094276621763727929995113767091469368530914995646219943936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogUp - q11EdgeS004G013082F02LogDown) / q11EdgeS004G013082F02LogDown)) + ((q11EdgeS004G013082F02LogK : Rat) * L2.hi))) = N3.frac (3399839717184) 1099511627776 := root129_rup_cert (3399839717184 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082F02LogPositive.lo = N3.frac (849959928965) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G013082F02LogPositive.hi = N3.frac (53122495581) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3399839715860 : Int) * 274877906944 = (849959928965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogK : Rat) * L2.lo))) = q11EdgeS004G013082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3399839717184 : Int) * 17179869184 = (53122495581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082F02LogY * q11EdgeS004G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F02LogY) * q11EdgeS004G013082F02LogP6) / ((1 : Rat) - (q11EdgeS004G013082F02LogY ^ 2))))) + ((q11EdgeS004G013082F02LogUp - q11EdgeS004G013082F02LogDown) / q11EdgeS004G013082F02LogDown)) + ((q11EdgeS004G013082F02LogK : Rat) * L2.hi))) = q11EdgeS004G013082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082F02LogValue : QI := ⟨((849959928965 : Rat) / 274877906944), ((53122495581 : Rat) / 17179869184)⟩
theorem q11EdgeS004G013082F02LogValue_exact : logI q11EdgeS004G013082F02LogArgument = q11EdgeS004G013082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082F02LogArgument q11EdgeS004G013082F02LogK q11EdgeS004G013082F02LogPositive q11EdgeS004G013082F02LogValue q11EdgeS004G013082F02LogK_exact q11EdgeS004G013082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F02LogArgument = N3.frac (685756646342638537940131523893680504211143401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (685756646342638537940131523893680504211143401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685756646342638537940131523893680504211143400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F02LogPositive.lo = N3.frac (849959928965) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G013082F02LogPositive.hi = N3.frac (53122495581) (17179869184) := rfl
  have hBridge11 : q11EdgeS004G013082F02LogValue.lo = N3.frac (849959928965) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G013082F02LogValue.hi = N3.frac (53122495581) (17179869184) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (849959928965 : Int) * 274877906944 = (849959928965 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G013082F02LogPositive.lo = q11EdgeS004G013082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53122495581 : Int) * 17179869184 = (53122495581 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS004G013082F02LogPositive.hi = q11EdgeS004G013082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082F02AtanMagnitude : Rat := ((25894943397331881029549 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082F02AtanReduced : Rat := ((3899814456050000000000 : Rat) / 25894943397331881029549)
def q11EdgeS004G013082F02AtanRatio : Rat := ((-10295685573131881029549 : Rat) / 107479588045377524118196)
def q11EdgeS004G013082F02AtanDown : Rat := ((-105324426801 : Rat) / 1099511627776)
def q11EdgeS004G013082F02AtanUp : Rat := ((-6582776675 : Rat) / 68719476736)
def q11EdgeS004G013082F02AtanIndex : Nat := 1
theorem q11EdgeS004G013082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082F02AtanArgument = q11EdgeS004G013082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082F02AtanArgument = N3.frac (25894943397331881029549) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (25894943397331881029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25894943397331881029549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082F02AtanMagnitude = N3.frac (25894943397331881029549) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25894943397331881029549 : Int) * 3899814456050000000000 = (25894943397331881029549 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082F02AtanArgument = q11EdgeS004G013082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082F02AtanMagnitude = q11EdgeS004G013082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G013082F02AtanMagnitude = N3.frac (25894943397331881029549) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (25894943397331881029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21995128941281881029548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (25894943397331881029549 : Int) = (3899814456050000000000 : Int) * 1 * (25894943397331881029549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082F02AtanMagnitude) = N3.frac (3899814456050000000000) (25894943397331881029549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082F02AtanReduced = N3.frac (3899814456050000000000) (25894943397331881029549) := rfl
  have hInt14 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 25894943397331881029549 = (3899814456050000000000 : Int) * 25894943397331881029549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082F02AtanMagnitude) = q11EdgeS004G013082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082F02AtanIndex_exact : atIdx q11EdgeS004G013082F02AtanReduced = q11EdgeS004G013082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G013082F02AtanReduced = N3.frac (3899814456050000000000) (25894943397331881029549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (25894943397331881029549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25894943397331881029548 rfl
  have hInt12 : (1 : Int) * 25894943397331881029549 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5303572251068118970451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (25894943397331881029549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25894943397331881029548 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3899814456050000000000 : Int) * 8 < (3 : Int) * 25894943397331881029549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46486314543595643088646 rfl
  have hBridge25 : q11EdgeS004G013082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G013082F02AtanIndex]
theorem q11EdgeS004G013082F02AtanRatio_exact : (q11EdgeS004G013082F02AtanReduced - (q11EdgeS004G013082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082F02AtanReduced * ((q11EdgeS004G013082F02AtanIndex : Rat) / 4)) = q11EdgeS004G013082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G013082F02AtanReduced = N3.frac (3899814456050000000000) (25894943397331881029549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G013082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G013082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103579773589327524118196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 4 - (1 : Int) * 25894943397331881029549) * (103579773589327524118196 : Int) = (-10295685573131881029549 : Int) * 25894943397331881029549 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082F02AtanReduced - ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10295685573131881029549) (103579773589327524118196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (25894943397331881029549 : Int) = (974953614012500000000 : Int) * 25894943397331881029549 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082F02AtanReduced * ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (25894943397331881029549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 25894943397331881029549 + (974953614012500000000 : Int) * 1) * (25894943397331881029549 : Int) = (26869897011344381029549 : Int) * 1 * 25894943397331881029549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082F02AtanReduced * ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26869897011344381029549) (25894943397331881029549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (103579773589327524118196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25894943397331881029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107479588045377524118196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26869897011344381029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10295685573131881029549 : Int) * 25894943397331881029549 * (107479588045377524118196 : Int) = (-10295685573131881029549 : Int) * 103579773589327524118196 * (26869897011344381029549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F02AtanReduced - ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F02AtanReduced * ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10295685573131881029549) (107479588045377524118196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082F02AtanRatio = N3.frac (-10295685573131881029549) (107479588045377524118196) := rfl
  have hInt35 : (107479588045377524118196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (107479588045377524118196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10295685573131881029549 : Int) * 107479588045377524118196 = (-10295685573131881029549 : Int) * 107479588045377524118196 := rfl
  have hBridge38 : ((q11EdgeS004G013082F02AtanReduced - ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F02AtanReduced * ((q11EdgeS004G013082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082F02AtanDown_exact : rdn q11EdgeS004G013082F02AtanRatio = q11EdgeS004G013082F02AtanDown := by
  have hBridge1 : q11EdgeS004G013082F02AtanRatio = N3.frac (-10295685573131881029549) (107479588045377524118196) := rfl
  have hInt2 : 0 < (107479588045377524118196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105324426801 : Int) * 107479588045377524118196 ≤ (-10295685573131881029549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102885704277350929017972 rfl
  have hInt4 : (-10295685573131881029549 : Int) * 1099511627776 < ((-105324426801 : Int)+1) * 107479588045377524118196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4593883768026595100223 rfl
  have hBridge5 : (rdn q11EdgeS004G013082F02AtanRatio) = N3.frac (-105324426801) 1099511627776 := root129_rdn_cert (-105324426801 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105324426801 : Int) * 1099511627776 = (-105324426801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082F02AtanRatio) = q11EdgeS004G013082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082F02AtanUp_exact : rup q11EdgeS004G013082F02AtanRatio = q11EdgeS004G013082F02AtanUp := by
  have hBridge1 : q11EdgeS004G013082F02AtanRatio = N3.frac (-10295685573131881029549) (107479588045377524118196) := rfl
  have hInt2 : 0 < (107479588045377524118196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105324426800 : Int)-1) * 107479588045377524118196 < (-10295685573131881029549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102885704277350929017971 rfl
  have hInt4 : (-10295685573131881029549 : Int) * 1099511627776 ≤ (-105324426800 : Int) * 107479588045377524118196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4593883768026595100224 rfl
  have hBridge5 : (rup q11EdgeS004G013082F02AtanRatio) = N3.frac (-105324426800) 1099511627776 := root129_rup_cert (-105324426800 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F02AtanUp = N3.frac (-6582776675) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105324426800 : Int) * 68719476736 = (-6582776675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082F02AtanRatio) = q11EdgeS004G013082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082F02AtanH0 : Rat := ((90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447 : Rat) / (35 * 2 ^ 400))
def q11EdgeS004G013082F02AtanH1 : Rat := ((74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739 : Rat) / (105 * 2 ^ 320))
def q11EdgeS004G013082F02AtanH2 : Rat := ((12287439756080126074691723560017500028960577398598541340660067900226163607 : Rat) / (35 * 2 ^ 240))
def q11EdgeS004G013082F02AtanH3 : Rat := ((1451149249651594307911400799496843117853823110965 : Rat) / (7 * 2 ^ 160))
def q11EdgeS004G013082F02AtanH4 : Rat := ((1199849536530208005265957 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G013082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F02AtanP1 : Rat := ((11093234880959207093601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082F02AtanP2 : Rat := ((123059860124130033576676154254174477575147201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082F02AtanP3 : Rat := ((1365131932774960308896967433432346776946549403723980376740960160801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082F02AtanP4 : Rat := ((15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082F02AtanP5 : Rat := ((167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082F02AtanP6 : Rat := ((1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082F02AtanH6_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 6 0 = q11EdgeS004G013082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082F02AtanH5_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 5 1 = q11EdgeS004G013082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11093234880959207093601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH6)) = q11EdgeS004G013082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F02AtanDown ^ 2) 5 0 q11EdgeS004G013082F02AtanH6 q11EdgeS004G013082F02AtanH5 q11EdgeS004G013082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3e17b3fa77506693 : q11EdgeS004G013082F02AtanH4 = N3.frac (1199849536530208005265957) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanH4_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 4 2 = q11EdgeS004G013082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH4 = N3.frac (1199849536530208005265957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e17b3fa77506693
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11093234880959207093601 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1008475898269018826691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH5) = N3.frac (-1008475898269018826691) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1008475898269018826691 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199849536530208005265957 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH5)) = N3.frac (1199849536530208005265957) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199849536530208005265957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199849536530208005265957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH5)) = q11EdgeS004G013082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F02AtanDown ^ 2) 4 1 q11EdgeS004G013082F02AtanH5 q11EdgeS004G013082F02AtanH4 q11EdgeS004G013082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_02fb6c53e9f11581 : q11EdgeS004G013082F02AtanH3 = N3.frac (1451149249651594307911400799496843117853823110965) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanH3_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 3 3 = q11EdgeS004G013082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH3 = N3.frac (1451149249651594307911400799496843117853823110965) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02fb6c53e9f11581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F02AtanH4 = N3.frac (1199849536530208005265957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e17b3fa77506693
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11093234880959207093601 : Int) * (1199849536530208005265957 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1478912525615515756040576174205700257444204573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH4) = N3.frac (-1478912525615515756040576174205700257444204573) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1478912525615515756040576174205700257444204573 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1451149249651594307911400799496843117853823110965 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH4)) = N3.frac (1451149249651594307911400799496843117853823110965) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1451149249651594307911400799496843117853823110965 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1451149249651594307911400799496843117853823110965 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH4)) = q11EdgeS004G013082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F02AtanDown ^ 2) 3 2 q11EdgeS004G013082F02AtanH4 q11EdgeS004G013082F02AtanH3 q11EdgeS004G013082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78d38379f64edac1 : q11EdgeS004G013082F02AtanH2 = N3.frac (12287439756080126074691723560017500028960577398598541340660067900226163607) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanH2_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 2 4 = q11EdgeS004G013082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH2 = N3.frac (12287439756080126074691723560017500028960577398598541340660067900226163607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78d38379f64edac1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F02AtanH3 = N3.frac (1451149249651594307911400799496843117853823110965) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02fb6c53e9f11581
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-11093234880959207093601 : Int) * (1451149249651594307911400799496843117853823110965 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-16097939473712846478271789036585916366361975906158273238235101764434965 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH3) = N3.frac (-16097939473712846478271789036585916366361975906158273238235101764434965) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-16097939473712846478271789036585916366361975906158273238235101764434965 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12287439756080126074691723560017500028960577398598541340660067900226163607 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH3)) = N3.frac (12287439756080126074691723560017500028960577398598541340660067900226163607) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12287439756080126074691723560017500028960577398598541340660067900226163607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12287439756080126074691723560017500028960577398598541340660067900226163607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH3)) = q11EdgeS004G013082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F02AtanDown ^ 2) 2 3 q11EdgeS004G013082F02AtanH3 q11EdgeS004G013082F02AtanH2 q11EdgeS004G013082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ce96a072b3d94ef : q11EdgeS004G013082F02AtanH1 = N3.frac (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanH1_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 1 5 = q11EdgeS004G013082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH1 = N3.frac (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ce96a072b3d94ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F02AtanH2 = N3.frac (12287439756080126074691723560017500028960577398598541340660067900226163607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78d38379f64edac1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11093234880959207093601 : Int) * (12287439756080126074691723560017500028960577398598541340660067900226163607 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-136307455299832946022794711143886609529720210434550210692848743583929827791254265404048788778807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH2) = N3.frac (-136307455299832946022794711143886609529720210434550210692848743583929827791254265404048788778807) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-136307455299832946022794711143886609529720210434550210692848743583929827791254265404048788778807 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH2)) = N3.frac (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH2)) = q11EdgeS004G013082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F02AtanDown ^ 2) 1 4 q11EdgeS004G013082F02AtanH2 q11EdgeS004G013082F02AtanH1 q11EdgeS004G013082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_661c53773984c24f : q11EdgeS004G013082F02AtanH0 = N3.frac (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanH0_exact : hsum (-q11EdgeS004G013082F02AtanDown ^ 2) 0 6 = q11EdgeS004G013082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge8 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (-11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F02AtanH0 = N3.frac (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_661c53773984c24f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F02AtanH1 = N3.frac (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ce96a072b3d94ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11093234880959207093601 : Int) * (74350623891332354045757375582502664182505497651179196316067910043025900918948656454591526676443739 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-274929644790802348474376938336282445999866139078719851578654591048922576995472827330413731901976242389123125998927804713 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH1) = N3.frac (-274929644790802348474376938336282445999866139078719851578654591048922576995472827330413731901976242389123125998927804713) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-274929644790802348474376938336282445999866139078719851578654591048922576995472827330413731901976242389123125998927804713 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH1)) = N3.frac (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F02AtanDown ^ 2)) * q11EdgeS004G013082F02AtanH1)) = q11EdgeS004G013082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F02AtanDown ^ 2) 0 5 q11EdgeS004G013082F02AtanH1 q11EdgeS004G013082F02AtanH0 q11EdgeS004G013082F02AtanH1_exact hBridge33
theorem q11EdgeS004G013082F02AtanP0_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb6db0591ad4c80a : q11EdgeS004G013082F02AtanP1 = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanP1_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP1 = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb6db0591ad4c80a
  have hBridge2 : q11EdgeS004G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge10 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11093234880959207093601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02AtanP0 * (q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11093234880959207093601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11093234880959207093601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F02AtanP0 * (q11EdgeS004G013082F02AtanDown ^ 2)) = q11EdgeS004G013082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02AtanDown ^ 2) 0 q11EdgeS004G013082F02AtanP0 q11EdgeS004G013082F02AtanP1 q11EdgeS004G013082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_632745aec365e6b7 : q11EdgeS004G013082F02AtanP2 = N3.frac (123059860124130033576676154254174477575147201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanP2_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP2 = N3.frac (123059860124130033576676154254174477575147201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_632745aec365e6b7
  have hBridge2 : q11EdgeS004G013082F02AtanP1 = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb6db0591ad4c80a
  have hBridge3 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge10 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11093234880959207093601 : Int) * (11093234880959207093601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123059860124130033576676154254174477575147201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02AtanP1 * (q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (123059860124130033576676154254174477575147201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123059860124130033576676154254174477575147201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123059860124130033576676154254174477575147201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F02AtanP1 * (q11EdgeS004G013082F02AtanDown ^ 2)) = q11EdgeS004G013082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02AtanDown ^ 2) 1 q11EdgeS004G013082F02AtanP1 q11EdgeS004G013082F02AtanP2 q11EdgeS004G013082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca337037b25fe795 : q11EdgeS004G013082F02AtanP3 = N3.frac (1365131932774960308896967433432346776946549403723980376740960160801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanP3_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP3 = N3.frac (1365131932774960308896967433432346776946549403723980376740960160801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca337037b25fe795
  have hBridge2 : q11EdgeS004G013082F02AtanP2 = N3.frac (123059860124130033576676154254174477575147201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_632745aec365e6b7
  have hBridge3 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge10 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123059860124130033576676154254174477575147201 : Int) * (11093234880959207093601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1365131932774960308896967433432346776946549403723980376740960160801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02AtanP2 * (q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (1365131932774960308896967433432346776946549403723980376740960160801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1365131932774960308896967433432346776946549403723980376740960160801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1365131932774960308896967433432346776946549403723980376740960160801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F02AtanP2 * (q11EdgeS004G013082F02AtanDown ^ 2)) = q11EdgeS004G013082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02AtanDown ^ 2) 2 q11EdgeS004G013082F02AtanP2 q11EdgeS004G013082F02AtanP3 q11EdgeS004G013082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cfa10b619fb87b30 : q11EdgeS004G013082F02AtanP4 = N3.frac (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanP4_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP4 = N3.frac (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfa10b619fb87b30
  have hBridge2 : q11EdgeS004G013082F02AtanP3 = N3.frac (1365131932774960308896967433432346776946549403723980376740960160801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca337037b25fe795
  have hBridge3 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge10 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1365131932774960308896967433432346776946549403723980376740960160801 : Int) * (11093234880959207093601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02AtanP3 * (q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F02AtanP3 * (q11EdgeS004G013082F02AtanDown ^ 2)) = q11EdgeS004G013082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02AtanDown ^ 2) 3 q11EdgeS004G013082F02AtanP3 q11EdgeS004G013082F02AtanP4 q11EdgeS004G013082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15e95ff07047188f : q11EdgeS004G013082F02AtanP5 = N3.frac (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanP5_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP5 = N3.frac (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_15e95ff07047188f
  have hBridge2 : q11EdgeS004G013082F02AtanP4 = N3.frac (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfa10b619fb87b30
  have hBridge3 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge10 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15143729173770449122890398851460980700264431532609720490570198763688915355172056818134401 : Int) * (11093234880959207093601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02AtanP4 * (q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F02AtanP4 * (q11EdgeS004G013082F02AtanDown ^ 2)) = q11EdgeS004G013082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02AtanDown ^ 2) 4 q11EdgeS004G013082F02AtanP4 q11EdgeS004G013082F02AtanP5 q11EdgeS004G013082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_81f9c01279513f39 : q11EdgeS004G013082F02AtanP6 = N3.frac (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanP6_exact : (q11EdgeS004G013082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G013082F02AtanP6 = N3.frac (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_81f9c01279513f39
  have hBridge2 : q11EdgeS004G013082F02AtanP5 = N3.frac (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_15e95ff07047188f
  have hBridge3 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105324426801 : Int) * (-105324426801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11093234880959207093601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F02AtanDown ^ 2) = (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanDown) := pow_two q11EdgeS004G013082F02AtanDown
  have hBridge10 : (q11EdgeS004G013082F02AtanDown ^ 2) = N3.frac (11093234880959207093601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167992944698269899770366204542047029225957772911075807875595068060287569570745177007405042964918814614205068001 : Int) * (11093234880959207093601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F02AtanP5 * (q11EdgeS004G013082F02AtanDown ^ 2)) = N3.frac (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F02AtanP5 * (q11EdgeS004G013082F02AtanDown ^ 2)) = q11EdgeS004G013082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F02AtanDown ^ 2) 5 q11EdgeS004G013082F02AtanP5 q11EdgeS004G013082F02AtanP6 q11EdgeS004G013082F02AtanP5_exact hBridge19
def q11EdgeS004G013082F02AtanSeries : QI := ⟨((-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571 : Rat) / (455 * 2 ^ 520)), ((-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS004G013082F02AtanShifted : QI := ⟨((22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701 : Rat) / (43392181396484375 * 2 ^ 520)), ((22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS004G013082F02AtanPositive : QI := ⟨((211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173 : Rat) / (43392181396484375 * 2 ^ 520)), ((211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS004G013082F02AtanValue : QI := ⟨((97672248145 : Rat) / 68719476736), ((781377985161 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1ae731b41aad5447 : q11EdgeS004G013082F02AtanSeries.lo = N3.frac (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_215cb6fee74bfa22 : q11EdgeS004G013082F02AtanSeries.hi = N3.frac (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanSeries_exact : atser q11EdgeS004G013082F02AtanRatio = q11EdgeS004G013082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082F02AtanRatio q11EdgeS004G013082F02AtanDown q11EdgeS004G013082F02AtanUp q11EdgeS004G013082F02AtanH0 q11EdgeS004G013082F02AtanP6 q11EdgeS004G013082F02AtanSeries
    q11EdgeS004G013082F02AtanDown_exact q11EdgeS004G013082F02AtanUp_exact q11EdgeS004G013082F02AtanH0_exact q11EdgeS004G013082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F02AtanDown = N3.frac (-105324426801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082F02AtanUp = N3.frac (-6582776675) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G013082F02AtanH0 = N3.frac (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_661c53773984c24f
  have hBridge7 : q11EdgeS004G013082F02AtanP6 = N3.frac (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_81f9c01279513f39
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-105324426801 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105324426800 rfl
  have hBridge11 : q11EdgeS004G013082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-105324426801 : Int) * (90103816088250998289482794081769133155539836609944103097494422887873744193593968984707173632902847857867487893047234463447 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-9490132782077758425455806753414249073621877668663557675393648709959597200847986759444854997718273244350403880549007163080808061643047 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanH0) = N3.frac (-9490132782077758425455806753414249073621877668663557675393648709959597200847986759444854997718273244350403880549007163080808061643047) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082F02AtanDown) = N3.frac (105324426801) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-105324426801) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (105324426801 : Int) * (1863585193881898752016231363050845075575984583967152550309317704456888621005095249426542209299397292763923711790478842246243776961601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) = N3.frac (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) / (13 : Rat)) = N3.frac (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-9490132782077758425455806753414249073621877668663557675393648709959597200847986759444854997718273244350403880549007163080808061643047 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanH0) - (((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) / (13 : Rat))) = N3.frac (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-9490132782077758425455806753414249073621877668663557675393648709959597200847986759444854997718273244350403880549007163080808061643047 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (196281042340441438145626811361529188203694101227552796973454202471322917023260985646258682149891191655131449956024509468903729103793914712268401 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-149147265173718326539942358449704401219101421230246625960022579427397816814758317177869944227934092624878135746598543898205943729410896886665253277481309263501 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanH0) + (((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) / (13 : Rat))) = N3.frac (-149147265173718326539942358449704401219101421230246625960022579427397816814758317177869944227934092624878135746598543898205943729410896886665253277481309263501) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6582776675 : Int) * 1099511627776 - (-105324426801 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G013082F02AtanUp - q11EdgeS004G013082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-149147265173718326539942358449704401219101421230246625960022579427397816814758317177869944227934092624878135746598543898205943729410896886665253277481309263501 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanH0) + (((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F02AtanUp - q11EdgeS004G013082F02AtanDown)) = N3.frac (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082F02AtanSeries.lo = N3.frac (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae731b41aad5447
  have hBridge53 : q11EdgeS004G013082F02AtanSeries.hi = N3.frac (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_215cb6fee74bfa22
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanH0) - (((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) / (13 : Rat))) = q11EdgeS004G013082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082F02AtanDown * q11EdgeS004G013082F02AtanH0) + (((-q11EdgeS004G013082F02AtanDown) * q11EdgeS004G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F02AtanUp - q11EdgeS004G013082F02AtanDown)) = q11EdgeS004G013082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_53703469a89522c8 : q11EdgeS004G013082F02AtanShifted.lo = N3.frac (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bfbfff463169f67 : q11EdgeS004G013082F02AtanShifted.hi = N3.frac (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanShifted_exact : atanS q11EdgeS004G013082F02AtanReduced = q11EdgeS004G013082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082F02AtanReduced q11EdgeS004G013082F02AtanRatio q11EdgeS004G013082F02AtanIndex q11EdgeS004G013082F02AtanSeries q11EdgeS004G013082F02AtanShifted
    q11EdgeS004G013082F02AtanIndex_exact q11EdgeS004G013082F02AtanRatio_exact q11EdgeS004G013082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082F02AtanSeries.lo = N3.frac (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae731b41aad5447
  have hBridge9 : q11EdgeS004G013082F02AtanSeries.hi = N3.frac (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_215cb6fee74bfa22
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-149147265173732066212906189350374595095896728273420884547108508123185958608931309782061572496929330732628628130014403099702865445073720147702518851511168051571 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G013082F02AtanSeries.lo) = N3.frac (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-149147265172297930949548581984425774479545530561131013805110017553756900398128773036706950870779353347984246899720822644545703715993468057731177107666947233421 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G013082F02AtanSeries.hi) = N3.frac (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082F02AtanShifted.lo = N3.frac (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53703469a89522c8
  have hBridge21 : q11EdgeS004G013082F02AtanShifted.hi = N3.frac (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bfbfff463169f67
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G013082F02AtanSeries.lo) = q11EdgeS004G013082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G013082F02AtanSeries.hi) = q11EdgeS004G013082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0942538390efcf7c : q11EdgeS004G013082F02AtanPositive.lo = N3.frac (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccaf109c6dfbae44 : q11EdgeS004G013082F02AtanPositive.hi = N3.frac (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F02AtanPositive_exact : atanP q11EdgeS004G013082F02AtanMagnitude = q11EdgeS004G013082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082F02AtanMagnitude q11EdgeS004G013082F02AtanReduced q11EdgeS004G013082F02AtanShifted q11EdgeS004G013082F02AtanPositive
    q11EdgeS004G013082F02AtanReduced_exact q11EdgeS004G013082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F02AtanMagnitude = N3.frac (25894943397331881029549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (25894943397331881029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21995128941281881029548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082F02AtanShifted.lo = N3.frac (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53703469a89522c8
  have hBridge24 : q11EdgeS004G013082F02AtanShifted.hi = N3.frac (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bfbfff463169f67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (22263152287451272613856287248243411428870033638104660386470164036925738363962709431121581718915781284192738797842384680890739396938949999062727840872405704894728746133393667 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F02AtanShifted.hi) = N3.frac (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (22263152287314502816866742351039179400226619848749200729196291315158860028765545122641886992487185656564398470885202533133034514244383665255904849655355925852988215845416701 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F02AtanShifted.lo) = N3.frac (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082F02AtanPositive.lo = N3.frac (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0942538390efcf7c
  have hBridge46 : q11EdgeS004G013082F02AtanPositive.hi = N3.frac (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccaf109c6dfbae44
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F02AtanShifted.hi) = q11EdgeS004G013082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F02AtanShifted.lo) = q11EdgeS004G013082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082F02AtanValue_exact : atanI q11EdgeS004G013082F02AtanArgument = q11EdgeS004G013082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082F02AtanArgument q11EdgeS004G013082F02AtanMagnitude q11EdgeS004G013082F02AtanPositive q11EdgeS004G013082F02AtanValue
    q11EdgeS004G013082F02AtanMagnitude_exact q11EdgeS004G013082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F02AtanArgument = N3.frac (25894943397331881029549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (25894943397331881029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25894943397331881029549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F02AtanPositive.lo = N3.frac (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0942538390efcf7c
  have hBridge10 : q11EdgeS004G013082F02AtanPositive.hi = N3.frac (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccaf109c6dfbae44
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1562755970320 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86464130907522519431764384265641789373900155955435745920105611116767050103181556777523714614874891921304048499599467191523040751083541392493282983724476930029870678433333248 rfl
  have hInt13 : (211690110121240615567688850406962633590619186704642072521487233202191606627801953726541104621487121256076724091024818292949959749118949954544380966992391710696028018837778173 : Int) * 1099511627776 < ((1562755970320 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62475141751751935653835746940013972051957057139523702001384146131607037633231135469665074585953747229061295628204516039396344421754243991433165021592131069970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS004G013082F02AtanPositive.lo) = N3.frac (1562755970320) 1099511627776 := root129_rdn_cert (1562755970320 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1562755970322 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87904841185617949331485744061218588942637470816656048474908626227513559297961852711613903379424488883842236708282933713230221205018186238826551400412678598114314428721659903 rfl
  have hInt17 : (211690110121377385365423091667463237894690601150025810985890391989433282202606566821262669786597780344941008363986143636459491352452536204505800884073630416657400789152338179 : Int) * 1099511627776 ≤ (1562755970322 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61034431473656505754114387144437172483219742278303399446581131020860528438450839535574885821404150266523107419521049517689163967819599145099896604903929401885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS004G013082F02AtanPositive.hi) = N3.frac (1562755970322) 1099511627776 := root129_rup_cert (1562755970322 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082F02AtanValue.lo = N3.frac (97672248145) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G013082F02AtanValue.hi = N3.frac (781377985161) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1562755970320 : Int) * 68719476736 = (97672248145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082F02AtanPositive.lo) = q11EdgeS004G013082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1562755970322 : Int) * 549755813888 = (781377985161 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082F02AtanPositive.hi) = q11EdgeS004G013082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082F02 : EV := ⟨⟨((3878476240295 : Rat) / 1099511627776), ((3878476243369 : Rat) / 1099511627776)⟩, ⟨((849959928965 : Rat) / 549755813888), ((53122495581 : Rat) / 34359738368)⟩, ⟨((97672248145 : Rat) / 68719476736), ((781377985161 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G013082F02AtU_exact : edge q11EdgeS004G013082F02U q11EdgeS004G013082Y = q11EdgeS004G013082F02 := by
  refine q11Edge082_exact q11EdgeS004G013082F02U q11EdgeS004G013082Y q11EdgeS004G013082F02LogArgument q11EdgeS004G013082F02AtanArgument q11EdgeS004G013082F02LogValue q11EdgeS004G013082F02AtanValue q11EdgeS004G013082F02
    q11EdgeS004G013082F02LogArgument_exact q11EdgeS004G013082F02AtanArgument_exact q11EdgeS004G013082F02LogValue_exact q11EdgeS004G013082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F02U = N3.frac (25894943397331881029549) (5580025277611661005000) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (5580025277611661005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580025277611661004999 rfl
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (25894943397331881029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25894943397331881029549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082F02LogValue.lo = N3.frac (849959928965) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G013082F02LogValue.hi = N3.frac (53122495581) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (849959928965 : Int) * (549755813888 : Int) = (849959928965 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) = N3.frac (849959928965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (53122495581 : Int) * (34359738368 : Int) = (53122495581 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) = N3.frac (53122495581) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082F02AtanValue.lo = N3.frac (97672248145) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G013082F02AtanValue.hi = N3.frac (781377985161) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((849959928965 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (300204115077 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) - (1 : Rat)) = N3.frac (300204115077) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25894943397331881029549 : Int) * (300204115077 : Int) * (3067651338009011840603327037440000 : Int) = (7773768567565021347355601233410273 : Int) * 5580025277611661005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) - (1 : Rat))) = N3.frac (7773768567565021347355601233410273) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (599150651954885125117837312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (97672248145 : Int) * (599150651954885125117837312 : Int) = (595161945735584057073828125 : Int) * 1116005055522332201 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.lo) = N3.frac (595161945735584057073828125) (599150651954885125117837312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (599150651954885125117837312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7773768567565021347355601233410273 : Int) * 599150651954885125117837312 + (595161945735584057073828125 : Int) * 3067651338009011840603327037440000) * (3067651338009011840603327037440000 : Int) = (10820997729731211719573601233410273 : Int) * 3067651338009011840603327037440000 * 599150651954885125117837312 := rfl
  have hBridge57 : ((q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.lo)) = N3.frac (10820997729731211719573601233410273) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((53122495581 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (18762757213 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) - (1 : Rat)) = N3.frac (18762757213) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (191728208625563240037707939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25894943397331881029549 : Int) * (18762757213 : Int) * (191728208625563240037707939840000 : Int) = (485860536008515475742028365886937 : Int) * 5580025277611661005000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) - (1 : Rat))) = N3.frac (485860536008515475742028365886937) (191728208625563240037707939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (781377985161 : Int) * (4793205215639081000942698496 : Int) = (4761295565890765916678203125 : Int) * 1116005055522332201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.hi) = N3.frac (4761295565890765916678203125) (4793205215639081000942698496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (191728208625563240037707939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (191728208625563240037707939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((485860536008515475742028365886937 : Int) * 4793205215639081000942698496 + (4761295565890765916678203125 : Int) * 191728208625563240037707939840000) * (191728208625563240037707939840000 : Int) = (676312358644146112409156490886937 : Int) * 191728208625563240037707939840000 * 4793205215639081000942698496 := rfl
  have hBridge77 : ((q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.hi)) = N3.frac (676312358644146112409156490886937) (191728208625563240037707939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3067651338009011840603327037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3878476240295 : Int) * 3067651338009011840603327037440000 ≤ (10820997729731211719573601233410273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46634369928660146638680225742848 rfl
  have hInt80 : (10820997729731211719573601233410273 : Int) * 1099511627776 < ((3878476240295 : Int)+1) * 3067651338009011840603327037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3021016968080351693964646811697151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.lo))) = N3.frac (3878476240295) 1099511627776 := root129_rdn_cert (3878476240295 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (191728208625563240037707939840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3878476243369 : Int)-1) * 191728208625563240037707939840000 < (676312358644146112409156490886937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100306634009985046422467863642111 rfl
  have hInt84 : (676312358644146112409156490886937 : Int) * 1099511627776 ≤ (3878476243369 : Int) * 191728208625563240037707939840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91421574615578193615240076197888 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.hi))) = N3.frac (3878476243369) 1099511627776 := root129_rup_cert (3878476243369 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082F02.g.lo = N3.frac (3878476240295) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3878476240295 : Int) * 1099511627776 = (3878476240295 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.lo))) = q11EdgeS004G013082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082F02.g.hi = N3.frac (3878476243369) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3878476243369 : Int) * 1099511627776 = (3878476243369 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F02AtanValue.hi))) = q11EdgeS004G013082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082F02.l.lo = N3.frac (849959928965) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (849959928965 : Int) * 549755813888 = (849959928965 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.lo) = q11EdgeS004G013082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082F02.l.hi = N3.frac (53122495581) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (53122495581 : Int) * 34359738368 = (53122495581 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F02LogValue.hi) = q11EdgeS004G013082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082F02.a.lo = N3.frac (97672248145) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (97672248145 : Int) * 68719476736 = (97672248145 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G013082F02AtanValue.lo = q11EdgeS004G013082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082F02.a.hi = N3.frac (781377985161) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (781377985161 : Int) * 549755813888 = (781377985161 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G013082F02AtanValue.hi = q11EdgeS004G013082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082F02_exact : edge (q11EdgeS004G013082X + frequencyEdge 2) q11EdgeS004G013082Y = q11EdgeS004G013082F02 := by
  rw [q11EdgeS004G013082F02U_exact]
  exact q11EdgeS004G013082F02AtU_exact

end Li2Lean.P0.Q11Data
end
