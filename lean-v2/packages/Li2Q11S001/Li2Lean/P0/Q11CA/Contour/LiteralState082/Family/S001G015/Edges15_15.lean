/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082E2U : Rat := ((2012495288267601925441 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082E2LogArgument : Rat := ((4287986459320014251513590434515730523044481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082E2AtanArgument : Rat := ((2012495288267601925441 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082E2U_exact : q11EdgeS001G015082X - 2 = q11EdgeS001G015082E2U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 1 - (2 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (2012495288267601925441 : Int) * 5009071115120639045000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082X - (2 : Rat)) = N3.frac (2012495288267601925441) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082E2U = N3.frac (2012495288267601925441) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2012495288267601925441 : Int) * 5009071115120639045000 = (2012495288267601925441 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X - (2 : Rat)) = q11EdgeS001G015082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082E2LogArgument_exact : q11EdgeS001G015082E2U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082E2LogArgument := by
  have hBridge1 : q11EdgeS001G015082E2U = N3.frac (2012495288267601925441) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012495288267601925441 : Int) * (2012495288267601925441 : Int) * (25090793436335922336315924129178512025000000 : Int) = (4050137285299298172091090434515730523044481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082E2U * q11EdgeS001G015082E2U) = N3.frac (4050137285299298172091090434515730523044481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2U ^ 2) = (q11EdgeS001G015082E2U * q11EdgeS001G015082E2U) := pow_two q11EdgeS001G015082E2U
  have hBridge8 : (q11EdgeS001G015082E2U ^ 2) = N3.frac (4050137285299298172091090434515730523044481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4050137285299298172091090434515730523044481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (4287986459320014251513590434515730523044481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082E2U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (4287986459320014251513590434515730523044481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082E2LogArgument = N3.frac (4287986459320014251513590434515730523044481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4287986459320014251513590434515730523044481 : Int) * 25090793436335922336315924129178512025000000 = (4287986459320014251513590434515730523044481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082E2U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082E2AtanArgument_exact : q11EdgeS001G015082E2U / q11EdgeS001G015082Y = q11EdgeS001G015082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G015082E2U = N3.frac (2012495288267601925441) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2012495288267601925441 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (2012495288267601925441 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082E2U / q11EdgeS001G015082Y) = N3.frac (2012495288267601925441) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082E2AtanArgument = N3.frac (2012495288267601925441) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2012495288267601925441 : Int) * 487697830650000000000 = (2012495288267601925441 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082E2U / q11EdgeS001G015082Y) = q11EdgeS001G015082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082E2LogK : Int := -2
def q11EdgeS001G015082E2LogDown : Rat := ((751620865833 : Rat) / 1099511627776)
def q11EdgeS001G015082E2LogUp : Rat := ((375810432917 : Rat) / 549755813888)
def q11EdgeS001G015082E2LogY : Rat := ((-347890761943 : Rat) / 1851132493609)
theorem q11EdgeS001G015082E2LogK_exact : logRed q11EdgeS001G015082E2LogArgument = q11EdgeS001G015082E2LogK := by
  have hBridge1 : q11EdgeS001G015082E2LogArgument = N3.frac (4287986459320014251513590434515730523044481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12436787584012346844021247282086359704606079 : Int) * 4287986459320014251513590434515730523044481 + (2125432059093622890201782147691281240731116 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082E2LogArgument.num = (4287986459320014251513590434515730523044481 : Int) ∧ q11EdgeS001G015082E2LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (-12436787584012346844021247282086359704606079) (2125432059093622890201782147691281240731116) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4287986459320014251513590434515730523044481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4287986459320014251513590434515730523044481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4287986459320014251513590434515730523044481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3136349179541990292039490516147314003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4287986459320014251513590434515730523044481 : Int) * 8 * (3136349179541990292039490516147314003125000 : Int) = (4287986459320014251513590434515730523044481 : Int) * 25090793436335922336315924129178512025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G015082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4287986459320014251513590434515730523044481) (3136349179541990292039490516147314003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3136349179541990292039490516147314003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3136349179541990292039490516147314003124999 rfl
  have hInt42 : (4 : Int) * 3136349179541990292039490516147314003125000 < (4287986459320014251513590434515730523044481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318562659792081586382809238957935556633442 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G015082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4287986459320014251513590434515730523044481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G015082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G015082E2LogDown_exact : rdn (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK) = q11EdgeS001G015082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G015082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G015082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G015082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G015082E2LogArgument = N3.frac (4287986459320014251513590434515730523044481) (25090793436335922336315924129178512025000000) := rfl
  have hInt11 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4287986459320014251513590434515730523044481 : Int) * 4 * (6272698359083980584078981032294628006250000 : Int) = (4287986459320014251513590434515730523044481 : Int) * 25090793436335922336315924129178512025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK) = N3.frac (4287986459320014251513590434515730523044481) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6272698359083980584078981032294628006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (751620865833 : Int) * 6272698359083980584078981032294628006250000 ≤ (4287986459320014251513590434515730523044481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4455848411621312090901564858129648106854256 rfl
  have hInt19 : (4287986459320014251513590434515730523044481 : Int) * 1099511627776 < ((751620865833 : Int)+1) * 6272698359083980584078981032294628006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1816849947462668493177416174164979899395743 rfl
  have hBridge20 : (rdn (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK)) = N3.frac (751620865833) 1099511627776 := root129_rdn_cert (751620865833 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G015082E2LogDown = N3.frac (751620865833) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (751620865833 : Int) * 1099511627776 = (751620865833 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK)) = q11EdgeS001G015082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G015082E2LogUp_exact : rup (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK) = q11EdgeS001G015082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G015082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G015082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G015082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G015082E2LogArgument = N3.frac (4287986459320014251513590434515730523044481) (25090793436335922336315924129178512025000000) := rfl
  have hInt18 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4287986459320014251513590434515730523044481 : Int) * 4 * (6272698359083980584078981032294628006250000 : Int) = (4287986459320014251513590434515730523044481 : Int) * 25090793436335922336315924129178512025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK) = N3.frac (4287986459320014251513590434515730523044481) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6272698359083980584078981032294628006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((751620865834 : Int)-1) * 6272698359083980584078981032294628006250000 < (4287986459320014251513590434515730523044481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4455848411621312090901564858129648106854255 rfl
  have hInt26 : (4287986459320014251513590434515730523044481 : Int) * 1099511627776 ≤ (751620865834 : Int) * 6272698359083980584078981032294628006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1816849947462668493177416174164979899395744 rfl
  have hBridge27 : (rup (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK)) = N3.frac (751620865834) 1099511627776 := root129_rup_cert (751620865834 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G015082E2LogUp = N3.frac (375810432917) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (751620865834 : Int) * 549755813888 = (375810432917 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G015082E2LogArgument / pow2z q11EdgeS001G015082E2LogK)) = q11EdgeS001G015082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G015082E2LogY_exact : logCoordinate q11EdgeS001G015082E2LogDown = q11EdgeS001G015082E2LogY := by
  have hBridge1 : q11EdgeS001G015082E2LogDown = N3.frac (751620865833) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751620865833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347890761943 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082E2LogDown - (1 : Rat)) = N3.frac (-347890761943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751620865833 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851132493609 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082E2LogDown + (1 : Rat)) = N3.frac (1851132493609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347890761943 : Int) * 1099511627776 * (1851132493609 : Int) = (-347890761943 : Int) * 1099511627776 * (1851132493609 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082E2LogDown - (1 : Rat)) / (q11EdgeS001G015082E2LogDown + (1 : Rat))) = N3.frac (-347890761943) (1851132493609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082E2LogDown = ((q11EdgeS001G015082E2LogDown - (1 : Rat)) / (q11EdgeS001G015082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082E2LogDown = N3.frac (-347890761943) (1851132493609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt23 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347890761943 : Int) * 1851132493609 = (-347890761943 : Int) * 1851132493609 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082E2LogDown = q11EdgeS001G015082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082E2LogH0 : Rat := ((236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564 : Rat) / 233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495)
def q11EdgeS001G015082E2LogH1 : Rat := ((23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181 : Rat) / 68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895)
def q11EdgeS001G015082E2LogH2 : Rat := ((4086792861033641059976826246243878761229605693734530555362196353082121978784 : Rat) / 19917288962153877572808922361355677689837735026853867831810411611616992671295)
def q11EdgeS001G015082E2LogH3 : Rat := ((170762276104780055332291575331959759747901979972345 : Rat) / 1162479255016226591361299295250521298248816716511939)
def q11EdgeS001G015082E2LogH4 : Rat := ((38782858438053348558510932 : Rat) / 339242459380612368158643219)
def q11EdgeS001G015082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082E2LogP1 : Rat := ((121027982245281097135249 : Rat) / 3426691508895074425844881)
def q11EdgeS001G015082E2LogP2 : Rat := ((14647772486364076478213151686907455194598292001 : Rat) / 11742214697133601932942417123742639376250673904161)
def q11EdgeS001G015082E2LogP3 : Rat := ((1772790348412588399494699515502578548151560281639735925945829491843249 : Rat) / 40236947398290661763250348204758944827955020256270440064263457801246449841)
def q11EdgeS001G015082E2LogP4 : Rat := ((214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001 : Rat) / 137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921)
def q11EdgeS001G015082E2LogP5 : Rat := ((25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249 : Rat) / 472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401)
def q11EdgeS001G015082E2LogP6 : Rat := ((3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001 : Rat) / 1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281)
theorem q11EdgeS001G015082E2LogH6_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 6 0 = q11EdgeS001G015082E2LogH6 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082E2LogH5_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 5 1 = q11EdgeS001G015082E2LogH5 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121027982245281097135249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3426691508895074425844881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH6)) = q11EdgeS001G015082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 5 0 q11EdgeS001G015082E2LogH6 q11EdgeS001G015082E2LogH5 q11EdgeS001G015082E2LogH6_exact hBridge32
theorem q11EdgeS001G015082E2LogH4_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 4 2 = q11EdgeS001G015082E2LogH4 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH4 = N3.frac (38782858438053348558510932) (339242459380612368158643219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37693606597845818684293691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121027982245281097135249 : Int) * (1 : Int) * (37693606597845818684293691 : Int) = (121027982245281097135249 : Int) * 3426691508895074425844881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH5) = N3.frac (121027982245281097135249) (37693606597845818684293691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37693606597845818684293691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339242459380612368158643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37693606597845818684293691 + (121027982245281097135249 : Int) * 9) * (339242459380612368158643219 : Int) = (38782858438053348558510932 : Int) * 9 * 37693606597845818684293691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH5)) = N3.frac (38782858438053348558510932) (339242459380612368158643219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339242459380612368158643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339242459380612368158643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38782858438053348558510932 : Int) * 339242459380612368158643219 = (38782858438053348558510932 : Int) * 339242459380612368158643219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH5)) = q11EdgeS001G015082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 4 1 q11EdgeS001G015082E2LogH5 q11EdgeS001G015082E2LogH4 q11EdgeS001G015082E2LogH5_exact hBridge32
theorem q11EdgeS001G015082E2LogH3_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 3 3 = q11EdgeS001G015082E2LogH3 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH3 = N3.frac (170762276104780055332291575331959759747901979972345) (1162479255016226591361299295250521298248816716511939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E2LogH4 = N3.frac (38782858438053348558510932) (339242459380612368158643219) := rfl
  have hInt19 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339242459380612368158643219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1162479255016226591361299295250521298248816716511939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121027982245281097135249 : Int) * (38782858438053348558510932 : Int) * (1162479255016226591361299295250521298248816716511939 : Int) = (4693811102461970852105961724742431426642449042068 : Int) * 3426691508895074425844881 * 339242459380612368158643219 := rfl
  have hBridge23 : ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH4) = N3.frac (4693811102461970852105961724742431426642449042068) (1162479255016226591361299295250521298248816716511939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1162479255016226591361299295250521298248816716511939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1162479255016226591361299295250521298248816716511939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1162479255016226591361299295250521298248816716511939 + (4693811102461970852105961724742431426642449042068 : Int) * 7) * (1162479255016226591361299295250521298248816716511939 : Int) = (170762276104780055332291575331959759747901979972345 : Int) * 7 * 1162479255016226591361299295250521298248816716511939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH4)) = N3.frac (170762276104780055332291575331959759747901979972345) (1162479255016226591361299295250521298248816716511939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1162479255016226591361299295250521298248816716511939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1162479255016226591361299295250521298248816716511939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170762276104780055332291575331959759747901979972345 : Int) * 1162479255016226591361299295250521298248816716511939 = (170762276104780055332291575331959759747901979972345 : Int) * 1162479255016226591361299295250521298248816716511939 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH4)) = q11EdgeS001G015082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 3 2 q11EdgeS001G015082E2LogH4 q11EdgeS001G015082E2LogH3 q11EdgeS001G015082E2LogH4_exact hBridge32
theorem q11EdgeS001G015082E2LogH2_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 2 4 = q11EdgeS001G015082E2LogH2 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH2 = N3.frac (4086792861033641059976826246243878761229605693734530555362196353082121978784) (19917288962153877572808922361355677689837735026853867831810411611616992671295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E2LogH3 = N3.frac (170762276104780055332291575331959759747901979972345) (1162479255016226591361299295250521298248816716511939) := rfl
  have hInt19 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1162479255016226591361299295250521298248816716511939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3983457792430775514561784472271135537967547005370773566362082322323398534259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121027982245281097135249 : Int) * (170762276104780055332291575331959759747901979972345 : Int) * (3983457792430775514561784472271135537967547005370773566362082322323398534259 : Int) = (20667013720573109083008354794548644652411737672751397800022806151744688905 : Int) * 3426691508895074425844881 * 1162479255016226591361299295250521298248816716511939 := rfl
  have hBridge23 : ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH3) = N3.frac (20667013720573109083008354794548644652411737672751397800022806151744688905) (3983457792430775514561784472271135537967547005370773566362082322323398534259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3983457792430775514561784472271135537967547005370773566362082322323398534259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19917288962153877572808922361355677689837735026853867831810411611616992671295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3983457792430775514561784472271135537967547005370773566362082322323398534259 + (20667013720573109083008354794548644652411737672751397800022806151744688905 : Int) * 5) * (19917288962153877572808922361355677689837735026853867831810411611616992671295 : Int) = (4086792861033641059976826246243878761229605693734530555362196353082121978784 : Int) * 5 * 3983457792430775514561784472271135537967547005370773566362082322323398534259 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH3)) = N3.frac (4086792861033641059976826246243878761229605693734530555362196353082121978784) (19917288962153877572808922361355677689837735026853867831810411611616992671295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19917288962153877572808922361355677689837735026853867831810411611616992671295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19917288962153877572808922361355677689837735026853867831810411611616992671295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4086792861033641059976826246243878761229605693734530555362196353082121978784 : Int) * 19917288962153877572808922361355677689837735026853867831810411611616992671295 = (4086792861033641059976826246243878761229605693734530555362196353082121978784 : Int) * 19917288962153877572808922361355677689837735026853867831810411611616992671295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH3)) = q11EdgeS001G015082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 2 3 q11EdgeS001G015082E2LogH3 q11EdgeS001G015082E2LogH2 q11EdgeS001G015082E2LogH3_exact hBridge32
theorem q11EdgeS001G015082E2LogH1_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 1 5 = q11EdgeS001G015082E2LogH1 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH1 = N3.frac (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181) (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E2LogH2 = N3.frac (4086792861033641059976826246243878761229605693734530555362196353082121978784) (19917288962153877572808922361355677689837735026853867831810411611616992671295) := rfl
  have hInt19 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19917288962153877572808922361355677689837735026853867831810411611616992671295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121027982245281097135249 : Int) * (4086792861033641059976826246243878761229605693734530555362196353082121978784 : Int) * (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) = (494616293825321048320170928104829382302175500836037388847020525572448980265638238489954161556557216 : Int) * 3426691508895074425844881 * 19917288962153877572808922361355677689837735026853867831810411611616992671295 := rfl
  have hBridge23 : ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH2) = N3.frac (494616293825321048320170928104829382302175500836037388847020525572448980265638238489954161556557216) (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 + (494616293825321048320170928104829382302175500836037388847020525572448980265638238489954161556557216 : Int) * 3) * (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) = (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181 : Int) * 3 * 68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH2)) = N3.frac (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181) (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181 : Int) * 68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 = (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181 : Int) * 68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH2)) = q11EdgeS001G015082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 1 4 q11EdgeS001G015082E2LogH2 q11EdgeS001G015082E2LogH1 q11EdgeS001G015082E2LogH2_exact hBridge32
theorem q11EdgeS001G015082E2LogH0_exact : hsum (q11EdgeS001G015082E2LogY ^ 2) 0 6 = q11EdgeS001G015082E2LogH0 := by
  have hBridge1 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt2 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge6 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge8 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E2LogH0 = N3.frac (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564) (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E2LogH1 = N3.frac (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181) (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895) := rfl
  have hInt19 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121027982245281097135249 : Int) * (23244751282766081598387655497413056103103667193094599455830517342678971155303647328884341666720354181 : Int) * (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) = (2813265345546588331173043453649975742375307858641274725971287711501002174454053637338786338035215132571947933826477739626069 : Int) * 3426691508895074425844881 * 68250404966822281650202453707924680162404475076775686200950490451319566525114027271183162515491390895 := rfl
  have hBridge23 : ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH1) = N3.frac (2813265345546588331173043453649975742375307858641274725971287711501002174454053637338786338035215132571947933826477739626069) (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 + (2813265345546588331173043453649975742375307858641274725971287711501002174454053637338786338035215132571947933826477739626069 : Int) * 1) * (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) = (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564 : Int) * 1 * 233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH1)) = N3.frac (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564) (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564 : Int) * 233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 = (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564 : Int) * 233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082E2LogY ^ 2) * q11EdgeS001G015082E2LogH1)) = q11EdgeS001G015082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 0 5 q11EdgeS001G015082E2LogH1 q11EdgeS001G015082E2LogH0 q11EdgeS001G015082E2LogH1_exact hBridge32
theorem q11EdgeS001G015082E2LogP0_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082E2LogP0 := by
  have hBridge1 : q11EdgeS001G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082E2LogP1_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082E2LogP1 := by
  have hBridge1 : q11EdgeS001G015082E2LogP1 = N3.frac (121027982245281097135249) (3426691508895074425844881) := rfl
  have hBridge2 : q11EdgeS001G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt4 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge8 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge10 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121027982245281097135249 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1 * 3426691508895074425844881 := rfl
  have hBridge15 : (q11EdgeS001G015082E2LogP0 * (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121027982245281097135249 : Int) * 3426691508895074425844881 = (121027982245281097135249 : Int) * 3426691508895074425844881 := rfl
  have hBridge19 : (q11EdgeS001G015082E2LogP0 * (q11EdgeS001G015082E2LogY ^ 2)) = q11EdgeS001G015082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 0 q11EdgeS001G015082E2LogP0 q11EdgeS001G015082E2LogP1 q11EdgeS001G015082E2LogP0_exact hBridge19
theorem q11EdgeS001G015082E2LogP2_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082E2LogP2 := by
  have hBridge1 : q11EdgeS001G015082E2LogP2 = N3.frac (14647772486364076478213151686907455194598292001) (11742214697133601932942417123742639376250673904161) := rfl
  have hBridge2 : q11EdgeS001G015082E2LogP1 = N3.frac (121027982245281097135249) (3426691508895074425844881) := rfl
  have hBridge3 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt4 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge8 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge10 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge9.trans hBridge8
  have hInt11 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11742214697133601932942417123742639376250673904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121027982245281097135249 : Int) * (121027982245281097135249 : Int) * (11742214697133601932942417123742639376250673904161 : Int) = (14647772486364076478213151686907455194598292001 : Int) * 3426691508895074425844881 * 3426691508895074425844881 := rfl
  have hBridge15 : (q11EdgeS001G015082E2LogP1 * (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (14647772486364076478213151686907455194598292001) (11742214697133601932942417123742639376250673904161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11742214697133601932942417123742639376250673904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11742214697133601932942417123742639376250673904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14647772486364076478213151686907455194598292001 : Int) * 11742214697133601932942417123742639376250673904161 = (14647772486364076478213151686907455194598292001 : Int) * 11742214697133601932942417123742639376250673904161 := rfl
  have hBridge19 : (q11EdgeS001G015082E2LogP1 * (q11EdgeS001G015082E2LogY ^ 2)) = q11EdgeS001G015082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 1 q11EdgeS001G015082E2LogP1 q11EdgeS001G015082E2LogP2 q11EdgeS001G015082E2LogP1_exact hBridge19
theorem q11EdgeS001G015082E2LogP3_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082E2LogP3 := by
  have hBridge1 : q11EdgeS001G015082E2LogP3 = N3.frac (1772790348412588399494699515502578548151560281639735925945829491843249) (40236947398290661763250348204758944827955020256270440064263457801246449841) := rfl
  have hBridge2 : q11EdgeS001G015082E2LogP2 = N3.frac (14647772486364076478213151686907455194598292001) (11742214697133601932942417123742639376250673904161) := rfl
  have hBridge3 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt4 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge8 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge10 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge9.trans hBridge8
  have hInt11 : (11742214697133601932942417123742639376250673904161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40236947398290661763250348204758944827955020256270440064263457801246449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14647772486364076478213151686907455194598292001 : Int) * (121027982245281097135249 : Int) * (40236947398290661763250348204758944827955020256270440064263457801246449841 : Int) = (1772790348412588399494699515502578548151560281639735925945829491843249 : Int) * 11742214697133601932942417123742639376250673904161 * 3426691508895074425844881 := rfl
  have hBridge15 : (q11EdgeS001G015082E2LogP2 * (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (1772790348412588399494699515502578548151560281639735925945829491843249) (40236947398290661763250348204758944827955020256270440064263457801246449841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40236947398290661763250348204758944827955020256270440064263457801246449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40236947398290661763250348204758944827955020256270440064263457801246449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1772790348412588399494699515502578548151560281639735925945829491843249 : Int) * 40236947398290661763250348204758944827955020256270440064263457801246449841 = (1772790348412588399494699515502578548151560281639735925945829491843249 : Int) * 40236947398290661763250348204758944827955020256270440064263457801246449841 := rfl
  have hBridge19 : (q11EdgeS001G015082E2LogP2 * (q11EdgeS001G015082E2LogY ^ 2)) = q11EdgeS001G015082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 2 q11EdgeS001G015082E2LogP2 q11EdgeS001G015082E2LogP3 q11EdgeS001G015082E2LogP2_exact hBridge19
theorem q11EdgeS001G015082E2LogP4_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082E2LogP4 := by
  have hBridge1 : q11EdgeS001G015082E2LogP4 = N3.frac (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001) (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921) := rfl
  have hBridge2 : q11EdgeS001G015082E2LogP3 = N3.frac (1772790348412588399494699515502578548151560281639735925945829491843249) (40236947398290661763250348204758944827955020256270440064263457801246449841) := rfl
  have hBridge3 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt4 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge8 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge10 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge9.trans hBridge8
  have hInt11 : (40236947398290661763250348204758944827955020256270440064263457801246449841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1772790348412588399494699515502578548151560281639735925945829491843249 : Int) * (121027982245281097135249 : Int) * (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 : Int) = (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001 : Int) * 40236947398290661763250348204758944827955020256270440064263457801246449841 * 3426691508895074425844881 := rfl
  have hBridge15 : (q11EdgeS001G015082E2LogP3 * (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001) (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001 : Int) * 137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 = (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001 : Int) * 137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 := rfl
  have hBridge19 : (q11EdgeS001G015082E2LogP3 * (q11EdgeS001G015082E2LogY ^ 2)) = q11EdgeS001G015082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 3 q11EdgeS001G015082E2LogP3 q11EdgeS001G015082E2LogP4 q11EdgeS001G015082E2LogP3_exact hBridge19
theorem q11EdgeS001G015082E2LogP5_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082E2LogP5 := by
  have hBridge1 : q11EdgeS001G015082E2LogP5 = N3.frac (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249) (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401) := rfl
  have hBridge2 : q11EdgeS001G015082E2LogP4 = N3.frac (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001) (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921) := rfl
  have hBridge3 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt4 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge8 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge10 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge9.trans hBridge8
  have hInt11 : (137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214557238812284439036873315127643108770372758429699164331298947951670351376030159706460584001 : Int) * (121027982245281097135249 : Int) * (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 : Int) = (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249 : Int) * 137879605993580366970105967086716525580615101165203406466566647376403164697200055093299318213113921 * 3426691508895074425844881 := rfl
  have hBridge15 : (q11EdgeS001G015082E2LogP4 * (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249) (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249 : Int) * 472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 = (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249 : Int) * 472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 := rfl
  have hBridge19 : (q11EdgeS001G015082E2LogP4 * (q11EdgeS001G015082E2LogY ^ 2)) = q11EdgeS001G015082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 4 q11EdgeS001G015082E2LogP4 q11EdgeS001G015082E2LogP5 q11EdgeS001G015082E2LogP4_exact hBridge19
theorem q11EdgeS001G015082E2LogP6_exact : (q11EdgeS001G015082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082E2LogP6 := by
  have hBridge1 : q11EdgeS001G015082E2LogP6 = N3.frac (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001) (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281) := rfl
  have hBridge2 : q11EdgeS001G015082E2LogP5 = N3.frac (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249) (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401) := rfl
  have hBridge3 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hInt4 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge8 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge10 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge9.trans hBridge8
  have hInt11 : (472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25967429689569697400821557194665286150517792081905932830740244721336355821447311579814237275325069083165016622551249 : Int) * (121027982245281097135249 : Int) * (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 : Int) = (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001 : Int) * 472470875108000255182408167324697782515640355429622415702493152819412846935711936976890442038205495677059659569784327688401 * 3426691508895074425844881 := rfl
  have hBridge15 : (q11EdgeS001G015082E2LogP5 * (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001) (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001 : Int) * 1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 = (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001 : Int) * 1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 := rfl
  have hBridge19 : (q11EdgeS001G015082E2LogP5 * (q11EdgeS001G015082E2LogY ^ 2)) = q11EdgeS001G015082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2LogY ^ 2) 5 q11EdgeS001G015082E2LogP5 q11EdgeS001G015082E2LogP6 q11EdgeS001G015082E2LogP5_exact hBridge19
def q11EdgeS001G015082E2LogPositive : QI := ⟨((-1942489290797 : Rat) / 1099511627776), ((-485622322283 : Rat) / 274877906944)⟩
theorem q11EdgeS001G015082E2LogPositive_exact : logPos q11EdgeS001G015082E2LogArgument q11EdgeS001G015082E2LogK = q11EdgeS001G015082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082E2LogArgument q11EdgeS001G015082E2LogK q11EdgeS001G015082E2LogDown q11EdgeS001G015082E2LogUp q11EdgeS001G015082E2LogY q11EdgeS001G015082E2LogH0 q11EdgeS001G015082E2LogP6 q11EdgeS001G015082E2LogPositive
    q11EdgeS001G015082E2LogDown_exact q11EdgeS001G015082E2LogUp_exact q11EdgeS001G015082E2LogY_exact q11EdgeS001G015082E2LogH0_exact q11EdgeS001G015082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E2LogDown = N3.frac (751620865833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082E2LogUp = N3.frac (375810432917) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082E2LogY = N3.frac (-347890761943) (1851132493609) := rfl
  have hBridge7 : q11EdgeS001G015082E2LogH0 = N3.frac (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564) (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495) := rfl
  have hBridge8 : q11EdgeS001G015082E2LogP6 = N3.frac (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001) (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751620865833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751620865832 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851132493609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851132493608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347890761943 : Int) * 1 < (0 : Int) * 1851132493609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347890761942 rfl
  have hBridge16 : q11EdgeS001G015082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082E2LogY) = N3.frac (347890761943) (1851132493609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347890761943) (1851132493609))
  have hInt18 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347890761943 : Int) * (236686348524006714646465086279375378087617283796304370498705398357110361407631462440899555146946935492716479420869719945384564 : Int) * (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) = (-82340994129523149385606916737279135249014883073272395060335591929542464041841011483503932846401116718750006152598846247536860316110847852 : Int) * 1851132493609 * 233873083178460126315292042825725402345241975937663095772734110645609359233177408803560768808911720360144531487043242205758495 := rfl
  have hBridge22 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0) = N3.frac (-82340994129523149385606916737279135249014883073272395060335591929542464041841011483503932846401116718750006152598846247536860316110847852) (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82340994129523149385606916737279135249014883073272395060335591929542464041841011483503932846401116718750006152598846247536860316110847852 : Int) * (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) = (-164681988259046298771213833474558270498029766146544790120671183859084928083682022967007865692802233437500012305197692495073720632221695704 : Int) * 1 * 432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) = N3.frac (-164681988259046298771213833474558270498029766146544790120671183859084928083682022967007865692802233437500012305197692495073720632221695704) (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2997005602146036485325262757715597285351042816154311700357145782757674791901073529142330261615929269383598088634581464588208126373993487823788035729760771029129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347890761943 : Int) * (3142785619424826568812171943884093001969175354607850210771221301627469545026348460013102572794338124114371888393773135681108626623586876001 : Int) * (2997005602146036485325262757715597285351042816154311700357145782757674791901073529142330261615929269383598088634581464588208126373993487823788035729760771029129 : Int) = (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * 1851132493609 * 1619011935932809654561112864700754594095001533934208655366740792032183106168119116628755389465802671315825831491816146954583273515394056806128925281 := rfl
  have hBridge32 : ((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) = N3.frac (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943) (2997005602146036485325262757715597285351042816154311700357145782757674791901073529142330261615929269383598088634581464588208126373993487823788035729760771029129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851132493609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347890761943 : Int) * (-347890761943 : Int) * (3426691508895074425844881 : Int) = (121027982245281097135249 : Int) * 1851132493609 * 1851132493609 := rfl
  have hBridge37 : (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) = N3.frac (121027982245281097135249) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082E2LogY ^ 2) = (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogY) := pow_two q11EdgeS001G015082E2LogY
  have hBridge39 : (q11EdgeS001G015082E2LogY ^ 2) = N3.frac (121027982245281097135249) (3426691508895074425844881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3426691508895074425844881 - (121027982245281097135249 : Int) * 1) * (3426691508895074425844881 : Int) = (3305663526649793328709632 : Int) * 1 * 3426691508895074425844881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2)) = N3.frac (3305663526649793328709632) (3426691508895074425844881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2997005602146036485325262757715597285351042816154311700357145782757674791901073529142330261615929269383598088634581464588208126373993487823788035729760771029129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3426691508895074425844881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2891153779808373859574640669590023066555013033483588674354749274438378474497191834603039706218743978249261815264519505332974597831066546552402781284504948441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3305663526649793328709632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * 3426691508895074425844881 * (2891153779808373859574640669590023066555013033483588674354749274438378474497191834603039706218743978249261815264519505332974597831066546552402781284504948441088 : Int) = (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * 2997005602146036485325262757715597285351042816154311700357145782757674791901073529142330261615929269383598088634581464588208126373993487823788035729760771029129 * (3305663526649793328709632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))) = N3.frac (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943) (2891153779808373859574640669590023066555013033483588674354749274438378474497191834603039706218743978249261815264519505332974597831066546552402781284504948441088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2891153779808373859574640669590023066555013033483588674354749274438378474497191834603039706218743978249261815264519505332974597831066546552402781284504948441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * (1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 : Int) = (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * 1 * 2891153779808373859574640669590023066555013033483588674354749274438378474497191834603039706218743978249261815264519505332974597831066546552402781284504948441088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2)))) = N3.frac (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943) (1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G015082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G015082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G015082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G015082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375810432917 : Int) * 1099511627776 - (751620865833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G015082E2LogUp - q11EdgeS001G015082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751620865833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751620865833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751620865833 : Int) = (1 : Int) * 1099511627776 * (751620865833 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082E2LogUp - q11EdgeS001G015082E2LogDown) / q11EdgeS001G015082E2LogDown) = N3.frac (1) (751620865833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26502242981576760379434206137908544776754286140266229514918535015685136016224258483861197307005153133951566639924762132218933813451443343397025495107962027376640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-164681988259046298771213833474558270498029766146544790120671183859084928083682022967007865692802233437500012305197692495073720632221695704 : Int) * 1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 - (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * 432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455) * (26502242981576760379434206137908544776754286140266229514918535015685136016224258483861197307005153133951566639924762132218933813451443343397025495107962027376640 : Int) = (-10081171169750212400930009118716812298520792548244531570434703861895620077704104277796671027898519869874364064231865865958375956563016549506686683688087603693787 : Int) * 432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 * 1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) = N3.frac (-10081171169750212400930009118716812298520792548244531570434703861895620077704104277796671027898519869874364064231865865958375956563016549506686683688087603693787) (26502242981576760379434206137908544776754286140266229514918535015685136016224258483861197307005153133951566639924762132218933813451443343397025495107962027376640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26502242981576760379434206137908544776754286140266229514918535015685136016224258483861197307005153133951566639924762132218933813451443343397025495107962027376640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2527450845868755376761837590971807935405186285044310523502210141724122621176172111879462938976779282946736015312648976537602788300651869144156026373668864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10081171169750212400930009118716812298520792548244531570434703861895620077704104277796671027898519869874364064231865865958375956563016549506686683688087603693787 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 26502242981576760379434206137908544776754286140266229514918535015685136016224258483861197307005153133951566639924762132218933813451443343397025495107962027376640) * (2527450845868755376761837590971807935405186285044310523502210141724122621176172111879462938976779282946736015312648976537602788300651869144156026373668864000000000000000000000 : Int) = (-4465206258024146319884409428323504390494490461266836873871800468717285341803629326714688915929173614623798659452979965270242045983772776842097152252841061544257499048234419179 : Int) * 26502242981576760379434206137908544776754286140266229514918535015685136016224258483861197307005153133951566639924762132218933813451443343397025495107962027376640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogK : Rat) * L2.hi)) = N3.frac (-4465206258024146319884409428323504390494490461266836873871800468717285341803629326714688915929173614623798659452979965270242045983772776842097152252841061544257499048234419179) (2527450845868755376761837590971807935405186285044310523502210141724122621176172111879462938976779282946736015312648976537602788300651869144156026373668864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-164681988259046298771213833474558270498029766146544790120671183859084928083682022967007865692802233437500012305197692495073720632221695704 : Int) * 1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 + (1093346083765206136434696818010564553332530613513902225794413324279852605958243911764982921812835912634522138330169494588785200387029933747642950829943 : Int) * 432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455) * (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 : Int) = (-30243513388982567988617352348333786914400276778155227224774866748301394562328526177983182789547438210211141802898162381556483464922677605946767338823538219787631 : Int) * 432930063652167965182803680185060682657642595633984662417915880991139766044620364842820635203605901731820442111255373818757876308584958455 * 1445576889904186929787320334795011533277506516741794337177374637219189237248595917301519853109371989124630907632259752666487298915533273276201390642252474220544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) = N3.frac (-30243513388982567988617352348333786914400276778155227224774866748301394562328526177983182789547438210211141802898162381556483464922677605946767338823538219787631) (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751620865833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30243513388982567988617352348333786914400276778155227224774866748301394562328526177983182789547438210211141802898162381556483464922677605946767338823538219787631 : Int) * 751620865833 + (1 : Int) * 79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920) * (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 : Int) = (-30243513388876787624395271794807229988221672469687173361652120920105807775152079693450461822792707383766715355298617005618372715109724306883995535767083467777391 : Int) * 79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 * 751620865833 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogUp - q11EdgeS001G015082E2LogDown) / q11EdgeS001G015082E2LogDown)) = N3.frac (-30243513388876787624395271794807229988221672469687173361652120920105807775152079693450461822792707383766715355298617005618372715109724306883995535767083467777391) (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7582352537606266130285512772915423806215558855132931570506630425172367863528516335638388816930337848840208045937946929612808364901955607432468079121006592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30243513388876787624395271794807229988221672469687173361652120920105807775152079693450461822792707383766715355298617005618372715109724306883995535767083467777391 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920) * (7582352537606266130285512772915423806215558855132931570506630425172367863528516335638388816930337848840208045937946929612808364901955607432468079121006592000000000000000000000 : Int) = (-13395618762592694088651625251977895805682870338966958011378993517508338546940110053695849157741573027331675059585383042415219798456720522219656733268963247788485373181285463103 : Int) * 79506728944730281138302618413725634330262858420798688544755605047055408048672775451583591921015459401854699919774286396656801440354330030191076485323886082129920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogUp - q11EdgeS001G015082E2LogDown) / q11EdgeS001G015082E2LogDown)) + ((q11EdgeS001G015082E2LogK : Rat) * L2.lo)) = N3.frac (-13395618762592694088651625251977895805682870338966958011378993517508338546940110053695849157741573027331675059585383042415219798456720522219656733268963247788485373181285463103) (7582352537606266130285512772915423806215558855132931570506630425172367863528516335638388816930337848840208045937946929612808364901955607432468079121006592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2527450845868755376761837590971807935405186285044310523502210141724122621176172111879462938976779282946736015312648976537602788300651869144156026373668864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1942489290797 : Int) * 2527450845868755376761837590971807935405186285044310523502210141724122621176172111879462938976779282946736015312648976537602788300651869144156026373668864000000000000000000000 ≤ (-4465206258024146319884409428323504390494490461266836873871800468717285341803629326714688915929173614623798659452979965270242045983772776842097152252841061544257499048234419179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165407458275429760904255352837145044188946240209441956529636321194238839349170799498781640884856787012551309736153135488328959254250232646278247142285564181003029667796484096 rfl
  have hInt115 : (-4465206258024146319884409428323504390494490461266836873871800468717285341803629326714688915929173614623798659452979965270242045983772776842097152252841061544257499048234419179 : Int) * 1099511627776 < ((-1942489290797 : Int)+1) * 2527450845868755376761837590971807935405186285044310523502210141724122621176172111879462938976779282946736015312648976537602788300651869144156026373668864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362043387593325615857582238134662891216240044834868566972573820529883781827001312380681298091922495934184705576495841049273829046401636497877779231383299818996970332203515903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogK : Rat) * L2.hi))) = N3.frac (-1942489290797) 1099511627776 := root129_rdn_cert (-1942489290797 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7582352537606266130285512772915423806215558855132931570506630425172367863528516335638388816930337848840208045937946929612808364901955607432468079121006592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1942489289132 : Int)-1) * 7582352537606266130285512772915423806215558855132931570506630425172367863528516335638388816930337848840208045937946929612808364901955607432468079121006592000000000000000000000 < (-13395618762592694088651625251977895805682870338966958011378993517508338546940110053695849157741573027331675059585383042415219798456720522219656733268963247788485373181285463103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5574569366159138798710864389390309833982689241396710368077128820474664764686054501473291946913953052403238910638536592184381050578578894961660185649779919878004923494482051071 rfl
  have hInt119 : (-13395618762592694088651625251977895805682870338966958011378993517508338546940110053695849157741573027331675059585383042415219798456720522219656733268963247788485373181285463103 : Int) * 1099511627776 ≤ (-1942489289132 : Int) * 7582352537606266130285512772915423806215558855132931570506630425172367863528516335638388816930337848840208045937946929612808364901955607432468079121006592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2007783171447127331574648383525113972232869613736221202429501604697703098842461834165096870016384796436969135299410337428427314323376712470807893471226672121995076505517948928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogUp - q11EdgeS001G015082E2LogDown) / q11EdgeS001G015082E2LogDown)) + ((q11EdgeS001G015082E2LogK : Rat) * L2.lo))) = N3.frac (-1942489289132) 1099511627776 := root129_rup_cert (-1942489289132 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082E2LogPositive.lo = N3.frac (-1942489290797) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082E2LogPositive.hi = N3.frac (-485622322283) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1942489290797 : Int) * 1099511627776 = (-1942489290797 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogK : Rat) * L2.hi))) = q11EdgeS001G015082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1942489289132 : Int) * 274877906944 = (-485622322283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082E2LogY * q11EdgeS001G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E2LogY) * q11EdgeS001G015082E2LogP6) / ((1 : Rat) - (q11EdgeS001G015082E2LogY ^ 2))))) + ((q11EdgeS001G015082E2LogUp - q11EdgeS001G015082E2LogDown) / q11EdgeS001G015082E2LogDown)) + ((q11EdgeS001G015082E2LogK : Rat) * L2.lo))) = q11EdgeS001G015082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082E2LogValue : QI := ⟨((-1942489290797 : Rat) / 1099511627776), ((-485622322283 : Rat) / 274877906944)⟩
theorem q11EdgeS001G015082E2LogValue_exact : logI q11EdgeS001G015082E2LogArgument = q11EdgeS001G015082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082E2LogArgument q11EdgeS001G015082E2LogK q11EdgeS001G015082E2LogPositive q11EdgeS001G015082E2LogValue q11EdgeS001G015082E2LogK_exact q11EdgeS001G015082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E2LogArgument = N3.frac (4287986459320014251513590434515730523044481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (4287986459320014251513590434515730523044481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287986459320014251513590434515730523044480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082E2LogPositive.lo = N3.frac (-1942489290797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082E2LogPositive.hi = N3.frac (-485622322283) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G015082E2LogValue.lo = N3.frac (-1942489290797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082E2LogValue.hi = N3.frac (-485622322283) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1942489290797 : Int) * 1099511627776 = (-1942489290797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082E2LogPositive.lo = q11EdgeS001G015082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-485622322283 : Int) * 274877906944 = (-485622322283 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G015082E2LogPositive.hi = q11EdgeS001G015082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082E2AtanMagnitude : Rat := ((2012495288267601925441 : Rat) / 487697830650000000000)
def q11EdgeS001G015082E2AtanReduced : Rat := ((487697830650000000000 : Rat) / 2012495288267601925441)
def q11EdgeS001G015082E2AtanRatio : Rat := ((-61703965667601925441 : Rat) / 8537678983720407701764)
def q11EdgeS001G015082E2AtanDown : Rat := ((-3973224331 : Rat) / 549755813888)
def q11EdgeS001G015082E2AtanUp : Rat := ((-7946448661 : Rat) / 1099511627776)
def q11EdgeS001G015082E2AtanIndex : Nat := 1
theorem q11EdgeS001G015082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082E2AtanArgument = q11EdgeS001G015082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082E2AtanArgument = N3.frac (2012495288267601925441) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (2012495288267601925441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2012495288267601925441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082E2AtanMagnitude = N3.frac (2012495288267601925441) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2012495288267601925441 : Int) * 487697830650000000000 = (2012495288267601925441 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082E2AtanArgument = q11EdgeS001G015082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082E2AtanMagnitude = q11EdgeS001G015082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G015082E2AtanMagnitude = N3.frac (2012495288267601925441) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (2012495288267601925441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1524797457617601925440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (2012495288267601925441 : Int) = (487697830650000000000 : Int) * 1 * (2012495288267601925441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082E2AtanMagnitude) = N3.frac (487697830650000000000) (2012495288267601925441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082E2AtanReduced = N3.frac (487697830650000000000) (2012495288267601925441) := rfl
  have hInt14 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 2012495288267601925441 = (487697830650000000000 : Int) * 2012495288267601925441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082E2AtanMagnitude) = q11EdgeS001G015082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082E2AtanIndex_exact : atIdx q11EdgeS001G015082E2AtanReduced = q11EdgeS001G015082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G015082E2AtanReduced = N3.frac (487697830650000000000) (2012495288267601925441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2012495288267601925441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2012495288267601925440 rfl
  have hInt12 : (1 : Int) * 2012495288267601925441 ≤ (487697830650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1889087356932398074559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G015082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2012495288267601925441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2012495288267601925440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (487697830650000000000 : Int) * 8 < (3 : Int) * 2012495288267601925441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135903219602805776322 rfl
  have hBridge25 : q11EdgeS001G015082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G015082E2AtanIndex]
theorem q11EdgeS001G015082E2AtanRatio_exact : (q11EdgeS001G015082E2AtanReduced - (q11EdgeS001G015082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082E2AtanReduced * ((q11EdgeS001G015082E2AtanIndex : Rat) / 4)) = q11EdgeS001G015082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G015082E2AtanReduced = N3.frac (487697830650000000000) (2012495288267601925441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G015082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G015082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G015082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8049981153070407701764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 4 - (1 : Int) * 2012495288267601925441) * (8049981153070407701764 : Int) = (-61703965667601925441 : Int) * 2012495288267601925441 * 4 := rfl
  have hBridge16 : (q11EdgeS001G015082E2AtanReduced - ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-61703965667601925441) (8049981153070407701764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (1 : Int) * (2012495288267601925441 : Int) = (121924457662500000000 : Int) * 2012495288267601925441 * 4 := rfl
  have hBridge22 : (q11EdgeS001G015082E2AtanReduced * ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (121924457662500000000) (2012495288267601925441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2012495288267601925441 + (121924457662500000000 : Int) * 1) * (2012495288267601925441 : Int) = (2134419745930101925441 : Int) * 1 * 2012495288267601925441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082E2AtanReduced * ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2134419745930101925441) (2012495288267601925441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8049981153070407701764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2012495288267601925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8537678983720407701764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2134419745930101925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-61703965667601925441 : Int) * 2012495288267601925441 * (8537678983720407701764 : Int) = (-61703965667601925441 : Int) * 8049981153070407701764 * (2134419745930101925441 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082E2AtanReduced - ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082E2AtanReduced * ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61703965667601925441) (8537678983720407701764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082E2AtanRatio = N3.frac (-61703965667601925441) (8537678983720407701764) := rfl
  have hInt35 : (8537678983720407701764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8537678983720407701764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-61703965667601925441 : Int) * 8537678983720407701764 = (-61703965667601925441 : Int) * 8537678983720407701764 := rfl
  have hBridge38 : ((q11EdgeS001G015082E2AtanReduced - ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082E2AtanReduced * ((q11EdgeS001G015082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082E2AtanDown_exact : rdn q11EdgeS001G015082E2AtanRatio = q11EdgeS001G015082E2AtanDown := by
  have hBridge1 : q11EdgeS001G015082E2AtanRatio = N3.frac (-61703965667601925441) (8537678983720407701764) := rfl
  have hInt2 : 0 < (8537678983720407701764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-7946448662 : Int) * 8537678983720407701764 ≤ (-61703965667601925441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5351141975751336190552 rfl
  have hInt4 : (-61703965667601925441 : Int) * 1099511627776 < ((-7946448662 : Int)+1) * 8537678983720407701764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3186537007969071511211 rfl
  have hBridge5 : (rdn q11EdgeS001G015082E2AtanRatio) = N3.frac (-7946448662) 1099511627776 := root129_rdn_cert (-7946448662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-7946448662 : Int) * 549755813888 = (-3973224331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082E2AtanRatio) = q11EdgeS001G015082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082E2AtanUp_exact : rup q11EdgeS001G015082E2AtanRatio = q11EdgeS001G015082E2AtanUp := by
  have hBridge1 : q11EdgeS001G015082E2AtanRatio = N3.frac (-61703965667601925441) (8537678983720407701764) := rfl
  have hInt2 : 0 < (8537678983720407701764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-7946448661 : Int)-1) * 8537678983720407701764 < (-61703965667601925441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351141975751336190551 rfl
  have hInt4 : (-61703965667601925441 : Int) * 1099511627776 ≤ (-7946448661 : Int) * 8537678983720407701764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3186537007969071511212 rfl
  have hBridge5 : (rup q11EdgeS001G015082E2AtanRatio) = N3.frac (-7946448661) 1099511627776 := root129_rup_cert (-7946448661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082E2AtanUp = N3.frac (-7946448661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-7946448661 : Int) * 1099511627776 = (-7946448661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082E2AtanRatio) = q11EdgeS001G015082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082E2AtanH0 : Rat := ((8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G015082E2AtanH1 : Rat := ((9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G015082E2AtanH2 : Rat := ((19130927111912918846650969937631059095361882362049710432785419658098200717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G015082E2AtanH3 : Rat := ((9042674015797410845711339064131803325056412571919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G015082E2AtanH4 : Rat := ((3324403925335970176863935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G015082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082E2AtanP1 : Rat := ((15786511584450397561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G015082E2AtanP2 : Rat := ((249213948005986601684466551210954748721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G015082E2AtanP3 : Rat := ((3934218877203126543189702302349628594635371299369306269481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G015082E2AtanP4 : Rat := ((62107591880730593281814558402180885304603286561914314234770968549940251135841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G015082E2AtanP5 : Rat := ((980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G015082E2AtanP6 : Rat := ((15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G015082E2AtanH6_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 6 0 = q11EdgeS001G015082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082E2AtanH5_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 5 1 = q11EdgeS001G015082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15786511584450397561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH6)) = q11EdgeS001G015082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E2AtanDown ^ 2) 5 0 q11EdgeS001G015082E2AtanH6 q11EdgeS001G015082E2AtanH5 q11EdgeS001G015082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_141a649bb4f1b1c0 : q11EdgeS001G015082E2AtanH4 = N3.frac (3324403925335970176863935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanH4_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 4 2 = q11EdgeS001G015082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH4 = N3.frac (3324403925335970176863935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_141a649bb4f1b1c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15786511584450397561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-15786511584450397561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH5) = N3.frac (-15786511584450397561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-15786511584450397561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324403925335970176863935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH5)) = N3.frac (3324403925335970176863935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324403925335970176863935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324403925335970176863935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH5)) = q11EdgeS001G015082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E2AtanDown ^ 2) 4 1 q11EdgeS001G015082E2AtanH5 q11EdgeS001G015082E2AtanH4 q11EdgeS001G015082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b048c15cce75fbc : q11EdgeS001G015082E2AtanH3 = N3.frac (9042674015797410845711339064131803325056412571919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanH3_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 3 3 = q11EdgeS001G015082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH3 = N3.frac (9042674015797410845711339064131803325056412571919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b048c15cce75fbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E2AtanH4 = N3.frac (3324403925335970176863935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_141a649bb4f1b1c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15786511584450397561 : Int) * (3324403925335970176863935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-52480741078708667708691185742551294952862535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH4) = N3.frac (-52480741078708667708691185742551294952862535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-52480741078708667708691185742551294952862535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042674015797410845711339064131803325056412571919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH4)) = N3.frac (9042674015797410845711339064131803325056412571919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042674015797410845711339064131803325056412571919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042674015797410845711339064131803325056412571919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH4)) = q11EdgeS001G015082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E2AtanDown ^ 2) 3 2 q11EdgeS001G015082E2AtanH4 q11EdgeS001G015082E2AtanH3 q11EdgeS001G015082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4cbb7f43749918ec : q11EdgeS001G015082E2AtanH2 = N3.frac (19130927111912918846650969937631059095361882362049710432785419658098200717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanH2_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 2 4 = q11EdgeS001G015082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH2 = N3.frac (19130927111912918846650969937631059095361882362049710432785419658098200717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4cbb7f43749918ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E2AtanH3 = N3.frac (9042674015797410845711339064131803325056412571919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b048c15cce75fbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15786511584450397561 : Int) * (9042674015797410845711339064131803325056412571919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-142752278104794423634662520171091766518341761320219625019498054689559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH3) = N3.frac (-142752278104794423634662520171091766518341761320219625019498054689559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-142752278104794423634662520171091766518341761320219625019498054689559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130927111912918846650969937631059095361882362049710432785419658098200717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH3)) = N3.frac (19130927111912918846650969937631059095361882362049710432785419658098200717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130927111912918846650969937631059095361882362049710432785419658098200717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130927111912918846650969937631059095361882362049710432785419658098200717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH3)) = q11EdgeS001G015082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E2AtanDown ^ 2) 2 3 q11EdgeS001G015082E2AtanH3 q11EdgeS001G015082E2AtanH2 q11EdgeS001G015082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_262361ff5a62e68d : q11EdgeS001G015082E2AtanH1 = N3.frac (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanH1_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 1 5 = q11EdgeS001G015082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH1 = N3.frac (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_262361ff5a62e68d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E2AtanH2 = N3.frac (19130927111912918846650969937631059095361882362049710432785419658098200717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4cbb7f43749918ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15786511584450397561 : Int) * (19130927111912918846650969937631059095361882362049710432785419658098200717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-302010602473489480682781809218171001805312267714940893959248789358551372478846489229425251237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH2) = N3.frac (-302010602473489480682781809218171001805312267714940893959248789358551372478846489229425251237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-302010602473489480682781809218171001805312267714940893959248789358551372478846489229425251237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH2)) = N3.frac (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH2)) = q11EdgeS001G015082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E2AtanDown ^ 2) 1 4 q11EdgeS001G015082E2AtanH2 q11EdgeS001G015082E2AtanH1 q11EdgeS001G015082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2c3b8627113210cb : q11EdgeS001G015082E2AtanH0 = N3.frac (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanH0_exact : hsum (-q11EdgeS001G015082E2AtanDown ^ 2) 0 6 = q11EdgeS001G015082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge8 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (-15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E2AtanH0 = N3.frac (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c3b8627113210cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E2AtanH1 = N3.frac (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_262361ff5a62e68d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15786511584450397561 : Int) * (9636670749118820046324981556572940783553365481958589548515544880252296852051895510059681552919643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-152129414416498543455283897419487759726961676910634881642357717491826269682175654205526902949674784776516211636190723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH1) = N3.frac (-152129414416498543455283897419487759726961676910634881642357717491826269682175654205526902949674784776516211636190723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-152129414416498543455283897419487759726961676910634881642357717491826269682175654205526902949674784776516211636190723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH1)) = N3.frac (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082E2AtanDown ^ 2)) * q11EdgeS001G015082E2AtanH1)) = q11EdgeS001G015082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E2AtanDown ^ 2) 0 5 q11EdgeS001G015082E2AtanH1 q11EdgeS001G015082E2AtanH0 q11EdgeS001G015082E2AtanH1_exact hBridge33
theorem q11EdgeS001G015082E2AtanP0_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d6dfc8320698006 : q11EdgeS001G015082E2AtanP1 = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanP1_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP1 = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d6dfc8320698006
  have hBridge2 : q11EdgeS001G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge10 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15786511584450397561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E2AtanP0 * (q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15786511584450397561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (15786511584450397561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E2AtanP0 * (q11EdgeS001G015082E2AtanDown ^ 2)) = q11EdgeS001G015082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2AtanDown ^ 2) 0 q11EdgeS001G015082E2AtanP0 q11EdgeS001G015082E2AtanP1 q11EdgeS001G015082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec0f0920617b2501 : q11EdgeS001G015082E2AtanP2 = N3.frac (249213948005986601684466551210954748721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanP2_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP2 = N3.frac (249213948005986601684466551210954748721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec0f0920617b2501
  have hBridge2 : q11EdgeS001G015082E2AtanP1 = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d6dfc8320698006
  have hBridge3 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge10 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15786511584450397561 : Int) * (15786511584450397561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (249213948005986601684466551210954748721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E2AtanP1 * (q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (249213948005986601684466551210954748721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249213948005986601684466551210954748721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (249213948005986601684466551210954748721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E2AtanP1 * (q11EdgeS001G015082E2AtanDown ^ 2)) = q11EdgeS001G015082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2AtanDown ^ 2) 1 q11EdgeS001G015082E2AtanP1 q11EdgeS001G015082E2AtanP2 q11EdgeS001G015082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc0d786157b4c11f : q11EdgeS001G015082E2AtanP3 = N3.frac (3934218877203126543189702302349628594635371299369306269481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanP3_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP3 = N3.frac (3934218877203126543189702302349628594635371299369306269481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cc0d786157b4c11f
  have hBridge2 : q11EdgeS001G015082E2AtanP2 = N3.frac (249213948005986601684466551210954748721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec0f0920617b2501
  have hBridge3 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge10 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249213948005986601684466551210954748721 : Int) * (15786511584450397561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3934218877203126543189702302349628594635371299369306269481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E2AtanP2 * (q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (3934218877203126543189702302349628594635371299369306269481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3934218877203126543189702302349628594635371299369306269481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3934218877203126543189702302349628594635371299369306269481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E2AtanP2 * (q11EdgeS001G015082E2AtanDown ^ 2)) = q11EdgeS001G015082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2AtanDown ^ 2) 2 q11EdgeS001G015082E2AtanP2 q11EdgeS001G015082E2AtanP3 q11EdgeS001G015082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_96bd374ff5c7d58b : q11EdgeS001G015082E2AtanP4 = N3.frac (62107591880730593281814558402180885304603286561914314234770968549940251135841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanP4_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP4 = N3.frac (62107591880730593281814558402180885304603286561914314234770968549940251135841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96bd374ff5c7d58b
  have hBridge2 : q11EdgeS001G015082E2AtanP3 = N3.frac (3934218877203126543189702302349628594635371299369306269481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cc0d786157b4c11f
  have hBridge3 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge10 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3934218877203126543189702302349628594635371299369306269481 : Int) * (15786511584450397561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (62107591880730593281814558402180885304603286561914314234770968549940251135841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E2AtanP3 * (q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (62107591880730593281814558402180885304603286561914314234770968549940251135841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62107591880730593281814558402180885304603286561914314234770968549940251135841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (62107591880730593281814558402180885304603286561914314234770968549940251135841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E2AtanP3 * (q11EdgeS001G015082E2AtanDown ^ 2)) = q11EdgeS001G015082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2AtanDown ^ 2) 3 q11EdgeS001G015082E2AtanP3 q11EdgeS001G015082E2AtanP4 q11EdgeS001G015082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08c56e02017c2cbf : q11EdgeS001G015082E2AtanP5 = N3.frac (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanP5_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP5 = N3.frac (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08c56e02017c2cbf
  have hBridge2 : q11EdgeS001G015082E2AtanP4 = N3.frac (62107591880730593281814558402180885304603286561914314234770968549940251135841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96bd374ff5c7d58b
  have hBridge3 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge10 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62107591880730593281814558402180885304603286561914314234770968549940251135841 : Int) * (15786511584450397561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E2AtanP4 * (q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E2AtanP4 * (q11EdgeS001G015082E2AtanDown ^ 2)) = q11EdgeS001G015082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2AtanDown ^ 2) 4 q11EdgeS001G015082E2AtanP4 q11EdgeS001G015082E2AtanP5 q11EdgeS001G015082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_afcf776c0038900e : q11EdgeS001G015082E2AtanP6 = N3.frac (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanP6_exact : (q11EdgeS001G015082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G015082E2AtanP6 = N3.frac (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_afcf776c0038900e
  have hBridge2 : q11EdgeS001G015082E2AtanP5 = N3.frac (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08c56e02017c2cbf
  have hBridge3 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3973224331 : Int) * (-3973224331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15786511584450397561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E2AtanDown ^ 2) = (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanDown) := pow_two q11EdgeS001G015082E2AtanDown
  have hBridge10 : (q11EdgeS001G015082E2AtanDown ^ 2) = N3.frac (15786511584450397561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (980462218707470965129222564868085339483129479656145917222698273222859882692323899889454266083801 : Int) * (15786511584450397561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E2AtanP5 * (q11EdgeS001G015082E2AtanDown ^ 2)) = N3.frac (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E2AtanP5 * (q11EdgeS001G015082E2AtanDown ^ 2)) = q11EdgeS001G015082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E2AtanDown ^ 2) 5 q11EdgeS001G015082E2AtanP5 q11EdgeS001G015082E2AtanP6 q11EdgeS001G015082E2AtanP5_exact hBridge19
def q11EdgeS001G015082E2AtanSeries : QI := ⟨((-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899 : Rat) / (45045 * 2 ^ 507)), ((-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G015082E2AtanShifted : QI := ⟨((427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G015082E2AtanPositive : QI := ⟨((2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G015082E2AtanValue : QI := ⟨((1465698247823 : Rat) / 1099511627776), ((1465698247825 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9cd60d29b650311e : q11EdgeS001G015082E2AtanSeries.lo = N3.frac (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9cdebe4cd71a05f7 : q11EdgeS001G015082E2AtanSeries.hi = N3.frac (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanSeries_exact : atser q11EdgeS001G015082E2AtanRatio = q11EdgeS001G015082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082E2AtanRatio q11EdgeS001G015082E2AtanDown q11EdgeS001G015082E2AtanUp q11EdgeS001G015082E2AtanH0 q11EdgeS001G015082E2AtanP6 q11EdgeS001G015082E2AtanSeries
    q11EdgeS001G015082E2AtanDown_exact q11EdgeS001G015082E2AtanUp_exact q11EdgeS001G015082E2AtanH0_exact q11EdgeS001G015082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E2AtanDown = N3.frac (-3973224331) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082E2AtanUp = N3.frac (-7946448661) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082E2AtanH0 = N3.frac (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c3b8627113210cb
  have hBridge7 : q11EdgeS001G015082E2AtanP6 = N3.frac (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_afcf776c0038900e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3973224331 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3973224330 rfl
  have hBridge11 : q11EdgeS001G015082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3973224331 : Int) * (8737636764698023211571544648710428309654756018941506818202571187608039433777539249533022157780329217720501306918803325437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-34716590988938307691818821945509121533351478824327091755884849529363827969492382187552084025254925001037292150167088014029999607647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanH0) = N3.frac (-34716590988938307691818821945509121533351478824327091755884849529363827969492382187552084025254925001037292150167088014029999607647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G015082E2AtanDown) = N3.frac (3973224331) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3973224331) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3973224331 : Int) * (15478078173741429690314625572376738536693746026806698377314758637746685747829740054094294888902361172315972992009361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) = N3.frac (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) / (13 : Rat)) = N3.frac (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-34716590988938307691818821945509121533351478824327091755884849529363827969492382187552084025254925001037292150167088014029999607647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanH0) - (((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) / (13 : Rat))) = N3.frac (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-34716590988938307691818821945509121533351478824327091755884849529363827969492382187552084025254925001037292150167088014029999607647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (61497876797029493748283865369322059052416928009242952226525217464887546827888053628332708620875803293195507511790461704962491 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-136401795450466303013584534070502747547191965855048130141715257312520217770943130226468719127764097288839176119595218976041593370197728920056458455955084269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanH0) + (((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) / (13 : Rat))) = N3.frac (-136401795450466303013584534070502747547191965855048130141715257312520217770943130226468719127764097288839176119595218976041593370197728920056458455955084269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7946448661 : Int) * 549755813888 - (-3973224331 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS001G015082E2AtanUp - q11EdgeS001G015082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-136401795450466303013584534070502747547191965855048130141715257312520217770943130226468719127764097288839176119595218976041593370197728920056458455955084269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanH0) + (((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G015082E2AtanUp - q11EdgeS001G015082E2AtanDown)) = N3.frac (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G015082E2AtanSeries.lo = N3.frac (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cd60d29b650311e
  have hBridge53 : q11EdgeS001G015082E2AtanSeries.hi = N3.frac (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cdebe4cd71a05f7
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanH0) - (((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) / (13 : Rat))) = q11EdgeS001G015082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G015082E2AtanDown * q11EdgeS001G015082E2AtanH0) + (((-q11EdgeS001G015082E2AtanDown) * q11EdgeS001G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G015082E2AtanUp - q11EdgeS001G015082E2AtanDown)) = q11EdgeS001G015082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_acab74361b94a097 : q11EdgeS001G015082E2AtanShifted.lo = N3.frac (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3239c894d5e0fd2e : q11EdgeS001G015082E2AtanShifted.hi = N3.frac (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanShifted_exact : atanS q11EdgeS001G015082E2AtanReduced = q11EdgeS001G015082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082E2AtanReduced q11EdgeS001G015082E2AtanRatio q11EdgeS001G015082E2AtanIndex q11EdgeS001G015082E2AtanSeries q11EdgeS001G015082E2AtanShifted
    q11EdgeS001G015082E2AtanIndex_exact q11EdgeS001G015082E2AtanRatio_exact q11EdgeS001G015082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G015082E2AtanSeries.lo = N3.frac (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cd60d29b650311e
  have hBridge9 : q11EdgeS001G015082E2AtanSeries.hi = N3.frac (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cdebe4cd71a05f7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-136401795450466303013584534496683033750606357530655317151117126545769528874996789156288476159434796806103387763940889718710910192042595976764358071345146899 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G015082E2AtanSeries.lo) = N3.frac (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-136401795433300877787878495244503718346016041020765219578196748341517931974272613872081958585977086984579533072611038786544063911173625640701778181098902509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G015082E2AtanSeries.hi) = N3.frac (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G015082E2AtanShifted.lo = N3.frac (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acab74361b94a097
  have hBridge21 : q11EdgeS001G015082E2AtanShifted.hi = N3.frac (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3239c894d5e0fd2e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G015082E2AtanSeries.lo) = q11EdgeS001G015082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G015082E2AtanSeries.hi) = q11EdgeS001G015082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G015082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe76d276d84ea200 : q11EdgeS001G015082E2AtanPositive.lo = N3.frac (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe2220cec746a31b : q11EdgeS001G015082E2AtanPositive.hi = N3.frac (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E2AtanPositive_exact : atanP q11EdgeS001G015082E2AtanMagnitude = q11EdgeS001G015082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082E2AtanMagnitude q11EdgeS001G015082E2AtanReduced q11EdgeS001G015082E2AtanShifted q11EdgeS001G015082E2AtanPositive
    q11EdgeS001G015082E2AtanReduced_exact q11EdgeS001G015082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E2AtanMagnitude = N3.frac (2012495288267601925441) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (2012495288267601925441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1524797457617601925440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082E2AtanShifted.lo = N3.frac (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acab74361b94a097
  have hBridge24 : q11EdgeS001G015082E2AtanShifted.hi = N3.frac (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3239c894d5e0fd2e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (427935002896757039115653717173881826007260012739547548508627914280395801657633432911210215734780389093420390657277829102576323443428017971359478381757892369368219967099299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082E2AtanShifted.hi) = N3.frac (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (427935002895120016595259085929704405076255983106726322984804211440445419483909588443929403817535082835728875552374811940402533551553741634107167736802233197529238435720797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082E2AtanShifted.lo) = N3.frac (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082E2AtanPositive.lo = N3.frac (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe76d276d84ea200
  have hBridge46 : q11EdgeS001G015082E2AtanPositive.hi = N3.frac (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe2220cec746a31b
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082E2AtanShifted.hi) = q11EdgeS001G015082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082E2AtanShifted.lo) = q11EdgeS001G015082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082E2AtanValue_exact : atanI q11EdgeS001G015082E2AtanArgument = q11EdgeS001G015082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082E2AtanArgument q11EdgeS001G015082E2AtanMagnitude q11EdgeS001G015082E2AtanPositive q11EdgeS001G015082E2AtanValue
    q11EdgeS001G015082E2AtanMagnitude_exact q11EdgeS001G015082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E2AtanArgument = N3.frac (2012495288267601925441) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (2012495288267601925441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2012495288267601925441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082E2AtanPositive.lo = N3.frac (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe76d276d84ea200
  have hBridge10 : q11EdgeS001G015082E2AtanPositive.hi = N3.frac (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe2220cec746a31b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1465698247823 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70419695665953595661224846638301527653141417188301879460905174699199597344855697414692006431007555416999243337898068998004606149047368476333968733942951962030907857043456 rfl
  have hInt13 : (2399381034512971590031437179782343571567133641304877080139783014268507659546553780541988752490303516117355589078788222461172360084371310081265493783600377179397029023641181 : Int) * 1099511627776 < ((1465698247823 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1729505596481039941139850957726923128250162305516896526816864108453758738336889484771793605248928391346449129300358076004561205876213953912425595783433048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS001G015082E2AtanPositive.lo) = N3.frac (1465698247823) 1099511627776 := root129_rdn_cert (1465698247823 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1465698247825 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70419709519225155255599319830361967176326404486556069427260747768194115996096965126209823812650670144205723021483817705275573247142388922295182645506342237953751030693887 rfl
  have hInt17 : (2399381034514608612560831437487255960182143049959524428943123235721984033751666471425034356085957548285979532242090919357163391839436867143530633488682342963179808377606563 : Int) * 1099511627776 ≤ (1465698247825 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1729505582627768381545476484534862688726977318218642336850508535384764219685648217060275787867285276619242649616772327297290238778118933466464381871869657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS001G015082E2AtanPositive.hi) = N3.frac (1465698247825) 1099511627776 := root129_rup_cert (1465698247825 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082E2AtanValue.lo = N3.frac (1465698247823) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082E2AtanValue.hi = N3.frac (1465698247825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465698247823 : Int) * 1099511627776 = (1465698247823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082E2AtanPositive.lo) = q11EdgeS001G015082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1465698247825 : Int) * 1099511627776 = (1465698247825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082E2AtanPositive.hi) = q11EdgeS001G015082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082E2 : EV := ⟨⟨((-689263399883 : Rat) / 1099511627776), ((-172315849887 : Rat) / 274877906944)⟩, ⟨((-1942489290797 : Rat) / 2199023255552), ((-485622322283 : Rat) / 549755813888)⟩, ⟨((1465698247823 : Rat) / 1099511627776), ((1465698247825 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082E2AtU_exact : edge q11EdgeS001G015082E2U q11EdgeS001G015082Y = q11EdgeS001G015082E2 := by
  refine q11Edge082_exact q11EdgeS001G015082E2U q11EdgeS001G015082Y q11EdgeS001G015082E2LogArgument q11EdgeS001G015082E2AtanArgument q11EdgeS001G015082E2LogValue q11EdgeS001G015082E2AtanValue q11EdgeS001G015082E2
    q11EdgeS001G015082E2LogArgument_exact q11EdgeS001G015082E2AtanArgument_exact q11EdgeS001G015082E2LogValue_exact q11EdgeS001G015082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E2U = N3.frac (2012495288267601925441) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (2012495288267601925441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2012495288267601925441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082E2LogValue.lo = N3.frac (-1942489290797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082E2LogValue.hi = N3.frac (-485622322283) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1942489290797 : Int) * (2199023255552 : Int) = (-1942489290797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) = N3.frac (-1942489290797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-485622322283 : Int) * (549755813888 : Int) = (-485622322283 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) = N3.frac (-485622322283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082E2AtanValue.lo = N3.frac (1465698247823) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082E2AtanValue.hi = N3.frac (1465698247825) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1942489290797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4141512546349 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4141512546349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2012495288267601925441 : Int) * (-4141512546349 : Int) * (11015063870864074645962584227840000 : Int) = (-8334774485828520835153051154764909 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8334774485828520835153051154764909) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1465698247823 : Int) * (8605518649112558317158268928 : Int) = (1116902899766848726835859375 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.lo) = N3.frac (1116902899766848726835859375) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8334774485828520835153051154764909 : Int) * 8605518649112558317158268928 + (1116902899766848726835859375 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (-6905138774126954464803151154764909 : Int) * 11015063870864074645962584227840000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.lo)) = N3.frac (-6905138774126954464803151154764909) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-485622322283 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1035378136171 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1035378136171) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2012495288267601925441 : Int) * (-1035378136171 : Int) * (2753765967716018661490646056960000 : Int) = (-2083693620619429045046873487226411 : Int) * 5009071115120639045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2083693620619429045046873487226411) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1465698247825 : Int) * (8605518649112558317158268928 : Int) = (1116902899768372782556640625 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.hi) = N3.frac (1116902899768372782556640625) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2753765967716018661490646056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2083693620619429045046873487226411 : Int) * 8605518649112558317158268928 + (1116902899768372782556640625 : Int) * 2753765967716018661490646056960000) * (2753765967716018661490646056960000 : Int) = (-1726284692693549754628748487226411 : Int) * 2753765967716018661490646056960000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.hi)) = N3.frac (-1726284692693549754628748487226411) (2753765967716018661490646056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-689263399883 : Int) * 11015063870864074645962584227840000 ≤ (-6905138774126954464803151154764909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669658565726718500011508148207616 rfl
  have hInt80 : (-6905138774126954464803151154764909 : Int) * 1099511627776 < ((-689263399883 : Int)+1) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10345405305137356145951076079632383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.lo))) = N3.frac (-689263399883) 1099511627776 := root129_rdn_cert (-689263399883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2753765967716018661490646056960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-689263399548 : Int)-1) * 2753765967716018661490646056960000 < (-1726284692693549754628748487226411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2007980995066713328553190242648063 rfl
  have hInt84 : (-1726284692693549754628748487226411 : Int) * 1099511627776 ≤ (-689263399548 : Int) * 2753765967716018661490646056960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745784972649305332937455814311936 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.hi))) = N3.frac (-689263399548) 1099511627776 := root129_rup_cert (-689263399548 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082E2.g.lo = N3.frac (-689263399883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-689263399883 : Int) * 1099511627776 = (-689263399883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.lo))) = q11EdgeS001G015082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082E2.g.hi = N3.frac (-172315849887) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-689263399548 : Int) * 274877906944 = (-172315849887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E2AtanValue.hi))) = q11EdgeS001G015082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082E2.l.lo = N3.frac (-1942489290797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1942489290797 : Int) * 2199023255552 = (-1942489290797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.lo) = q11EdgeS001G015082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082E2.l.hi = N3.frac (-485622322283) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-485622322283 : Int) * 549755813888 = (-485622322283 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E2LogValue.hi) = q11EdgeS001G015082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082E2.a.lo = N3.frac (1465698247823) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1465698247823 : Int) * 1099511627776 = (1465698247823 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082E2AtanValue.lo = q11EdgeS001G015082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082E2.a.hi = N3.frac (1465698247825) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1465698247825 : Int) * 1099511627776 = (1465698247825 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082E2AtanValue.hi = q11EdgeS001G015082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082E2_exact : edge (q11EdgeS001G015082X - 2) q11EdgeS001G015082Y = q11EdgeS001G015082E2 := by
  rw [q11EdgeS001G015082E2U_exact]
  exact q11EdgeS001G015082E2AtU_exact

end Li2Lean.P0.Q11Data
end
