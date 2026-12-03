/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082E2U : Rat := ((2029341675339595178449 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082E2LogArgument : Rat := ((4150644434525135209729060009375808154045601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082E2AtanArgument : Rat := ((2029341675339595178449 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082E2U_exact : q11EdgeS000G020082X - 2 = q11EdgeS000G020082E2U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 1 - (2 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (2029341675339595178449 : Int) * 5001236315068554005000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082X - (2 : Rat)) = N3.frac (2029341675339595178449) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082E2U = N3.frac (2029341675339595178449) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2029341675339595178449 : Int) * 5001236315068554005000 = (2029341675339595178449 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X - (2 : Rat)) = q11EdgeS000G020082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082E2LogArgument_exact : q11EdgeS000G020082E2U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082E2LogArgument := by
  have hBridge1 : q11EdgeS000G020082E2U = N3.frac (2029341675339595178449) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2029341675339595178449 : Int) * (2029341675339595178449 : Int) * (25012364679160488783694082801601540025000000 : Int) = (4118227635270114921626560009375808154045601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082E2U * q11EdgeS000G020082E2U) = N3.frac (4118227635270114921626560009375808154045601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2U ^ 2) = (q11EdgeS000G020082E2U * q11EdgeS000G020082E2U) := pow_two q11EdgeS000G020082E2U
  have hBridge8 : (q11EdgeS000G020082E2U ^ 2) = N3.frac (4118227635270114921626560009375808154045601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4118227635270114921626560009375808154045601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (4150644434525135209729060009375808154045601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082E2U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (4150644434525135209729060009375808154045601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082E2LogArgument = N3.frac (4150644434525135209729060009375808154045601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4150644434525135209729060009375808154045601 : Int) * 25012364679160488783694082801601540025000000 = (4150644434525135209729060009375808154045601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082E2U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082E2AtanArgument_exact : q11EdgeS000G020082E2U / q11EdgeS000G020082Y = q11EdgeS000G020082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G020082E2U = N3.frac (2029341675339595178449) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2029341675339595178449 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (2029341675339595178449 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082E2U / q11EdgeS000G020082Y) = N3.frac (2029341675339595178449) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082E2AtanArgument = N3.frac (2029341675339595178449) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2029341675339595178449 : Int) * 180046658550000000000 = (2029341675339595178449 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082E2U / q11EdgeS000G020082Y) = q11EdgeS000G020082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082E2LogK : Int := -3
def q11EdgeS000G020082E2LogDown : Rat := ((364914063669 : Rat) / 274877906944)
def q11EdgeS000G020082E2LogUp : Rat := ((1459656254677 : Rat) / 1099511627776)
def q11EdgeS000G020082E2LogY : Rat := ((90036156725 : Rat) / 639791970613)
theorem q11EdgeS000G020082E2LogK_exact : logRed q11EdgeS000G020082E2LogArgument = q11EdgeS000G020082E2LogK := by
  have hBridge1 : q11EdgeS000G020082E2LogArgument = N3.frac (4150644434525135209729060009375808154045601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7242636072885912558009451489572707040685599 : Int) * 4150644434525135209729060009375808154045601 + (1201869854882664285252728566980709420194262 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082E2LogArgument.num = (4150644434525135209729060009375808154045601 : Int) ∧ q11EdgeS000G020082E2LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (-7242636072885912558009451489572707040685599) (1201869854882664285252728566980709420194262) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4150644434525135209729060009375808154045601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4150644434525135209729060009375808154045601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4150644434525135209729060009375808154045601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3126545584895061097961760350200192503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4150644434525135209729060009375808154045601 : Int) * 8 * (3126545584895061097961760350200192503125000 : Int) = (4150644434525135209729060009375808154045601 : Int) * 25012364679160488783694082801601540025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G020082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4150644434525135209729060009375808154045601) (3126545584895061097961760350200192503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3126545584895061097961760350200192503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126545584895061097961760350200192503124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4150644434525135209729060009375808154045601 : Int) * 3 ≤ (4 : Int) * 3126545584895061097961760350200192503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54249036004838762659861372673345550363197 rfl
  have hBridge43 : (q11EdgeS000G020082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3126545584895061097961760350200192503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126545584895061097961760350200192503124999 rfl
  have hInt46 : (2 : Int) * 3126545584895061097961760350200192503125000 ≤ (4150644434525135209729060009375808154045601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6198842133785283433263659327727039455886803 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G020082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4150644434525135209729060009375808154045601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G020082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G020082E2LogDown_exact : rdn (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK) = q11EdgeS000G020082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G020082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G020082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G020082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G020082E2LogArgument = N3.frac (4150644434525135209729060009375808154045601) (25012364679160488783694082801601540025000000) := rfl
  have hInt11 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3126545584895061097961760350200192503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4150644434525135209729060009375808154045601 : Int) * 8 * (3126545584895061097961760350200192503125000 : Int) = (4150644434525135209729060009375808154045601 : Int) * 25012364679160488783694082801601540025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK) = N3.frac (4150644434525135209729060009375808154045601) (3126545584895061097961760350200192503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3126545584895061097961760350200192503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1459656254676 : Int) * 3126545584895061097961760350200192503125000 ≤ (4150644434525135209729060009375808154045601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2417787294638472598089509244521589379713376 rfl
  have hInt19 : (4150644434525135209729060009375808154045601 : Int) * 1099511627776 < ((1459656254676 : Int)+1) * 3126545584895061097961760350200192503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708758290256588499872251105678603123411623 rfl
  have hBridge20 : (rdn (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK)) = N3.frac (1459656254676) 1099511627776 := root129_rdn_cert (1459656254676 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G020082E2LogDown = N3.frac (364914063669) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1459656254676 : Int) * 274877906944 = (364914063669 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK)) = q11EdgeS000G020082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G020082E2LogUp_exact : rup (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK) = q11EdgeS000G020082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G020082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G020082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G020082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G020082E2LogArgument = N3.frac (4150644434525135209729060009375808154045601) (25012364679160488783694082801601540025000000) := rfl
  have hInt18 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3126545584895061097961760350200192503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4150644434525135209729060009375808154045601 : Int) * 8 * (3126545584895061097961760350200192503125000 : Int) = (4150644434525135209729060009375808154045601 : Int) * 25012364679160488783694082801601540025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK) = N3.frac (4150644434525135209729060009375808154045601) (3126545584895061097961760350200192503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3126545584895061097961760350200192503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1459656254677 : Int)-1) * 3126545584895061097961760350200192503125000 < (4150644434525135209729060009375808154045601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2417787294638472598089509244521589379713375 rfl
  have hInt26 : (4150644434525135209729060009375808154045601 : Int) * 1099511627776 ≤ (1459656254677 : Int) * 3126545584895061097961760350200192503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708758290256588499872251105678603123411624 rfl
  have hBridge27 : (rup (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK)) = N3.frac (1459656254677) 1099511627776 := root129_rup_cert (1459656254677 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G020082E2LogUp = N3.frac (1459656254677) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1459656254677 : Int) * 1099511627776 = (1459656254677 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G020082E2LogArgument / pow2z q11EdgeS000G020082E2LogK)) = q11EdgeS000G020082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G020082E2LogY_exact : logCoordinate q11EdgeS000G020082E2LogDown = q11EdgeS000G020082E2LogY := by
  have hBridge1 : q11EdgeS000G020082E2LogDown = N3.frac (364914063669) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((364914063669 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (90036156725 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082E2LogDown - (1 : Rat)) = N3.frac (90036156725) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((364914063669 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (639791970613 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082E2LogDown + (1 : Rat)) = N3.frac (639791970613) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90036156725 : Int) * 274877906944 * (639791970613 : Int) = (90036156725 : Int) * 274877906944 * (639791970613 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082E2LogDown - (1 : Rat)) / (q11EdgeS000G020082E2LogDown + (1 : Rat))) = N3.frac (90036156725) (639791970613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082E2LogDown = ((q11EdgeS000G020082E2LogDown - (1 : Rat)) / (q11EdgeS000G020082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082E2LogDown = N3.frac (90036156725) (639791970613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt23 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90036156725 : Int) * 639791970613 = (90036156725 : Int) * 639791970613 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082E2LogDown = q11EdgeS000G020082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082E2LogH0 : Rat := ((8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732 : Rat) / 7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357)
def q11EdgeS000G020082E2LogH1 : Rat := ((6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151 : Rat) / 19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453)
def q11EdgeS000G020082E2LogH2 : Rat := ((48212667962501914559827752117023344758068832894563206677998993819393506912 : Rat) / 237648978168295709566656375390023251909910230503586496395184888515900675185)
def q11EdgeS000G020082E2LogH3 : Rat := ((16847505756765140009823435687013125367570789602239 : Rat) / 116115013275102517667377315387618178511521976043173)
def q11EdgeS000G020082E2LogH4 : Rat := ((4575630007929803276084084 : Rat) / 40524042800425719703981131)
def q11EdgeS000G020082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082E2LogP1 : Rat := ((8106509517808762725625 : Rat) / 409333765660865855595769)
def q11EdgeS000G020082E2LogP2 : Rat := ((65715496562324058754201941692610379031640625 : Rat) / 167554131710104643098668564772897804489930701361)
def q11EdgeS000G020082E2LogP3 : Rat := ((532723298350009010044550727513586130477954866753122144990478515625 : Rat) / 68585563684933826714763744701305411806611899135234198093848452674141609)
def q11EdgeS000G020082E2LogP4 : Rat := ((4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625 : Rat) / 28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321)
def q11EdgeS000G020082E2LogP5 : Rat := ((35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625 : Rat) / 11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849)
def q11EdgeS000G020082E2LogP6 : Rat := ((283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625 : Rat) / 4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881)
theorem q11EdgeS000G020082E2LogH6_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 6 0 = q11EdgeS000G020082E2LogH6 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082E2LogH5_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 5 1 = q11EdgeS000G020082E2LogH5 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8106509517808762725625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 409333765660865855595769 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH6)) = q11EdgeS000G020082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 5 0 q11EdgeS000G020082E2LogH6 q11EdgeS000G020082E2LogH5 q11EdgeS000G020082E2LogH6_exact hBridge32
theorem q11EdgeS000G020082E2LogH4_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 4 2 = q11EdgeS000G020082E2LogH4 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH4 = N3.frac (4575630007929803276084084) (40524042800425719703981131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4502671422269524411553459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8106509517808762725625 : Int) * (1 : Int) * (4502671422269524411553459 : Int) = (8106509517808762725625 : Int) * 409333765660865855595769 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH5) = N3.frac (8106509517808762725625) (4502671422269524411553459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4502671422269524411553459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40524042800425719703981131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4502671422269524411553459 + (8106509517808762725625 : Int) * 9) * (40524042800425719703981131 : Int) = (4575630007929803276084084 : Int) * 9 * 4502671422269524411553459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH5)) = N3.frac (4575630007929803276084084) (40524042800425719703981131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40524042800425719703981131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40524042800425719703981131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4575630007929803276084084 : Int) * 40524042800425719703981131 = (4575630007929803276084084 : Int) * 40524042800425719703981131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH5)) = q11EdgeS000G020082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 4 1 q11EdgeS000G020082E2LogH5 q11EdgeS000G020082E2LogH4 q11EdgeS000G020082E2LogH5_exact hBridge32
theorem q11EdgeS000G020082E2LogH3_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 3 3 = q11EdgeS000G020082E2LogH3 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH3 = N3.frac (16847505756765140009823435687013125367570789602239) (116115013275102517667377315387618178511521976043173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E2LogH4 = N3.frac (4575630007929803276084084) (40524042800425719703981131) := rfl
  have hInt19 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40524042800425719703981131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16587859039300359666768187912516882644503139434739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8106509517808762725625 : Int) * (4575630007929803276084084 : Int) * (16587859039300359666768187912516882644503139434739 : Int) = (37092388209254334722178253499463246152521452500 : Int) * 409333765660865855595769 * 40524042800425719703981131 := rfl
  have hBridge23 : ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH4) = N3.frac (37092388209254334722178253499463246152521452500) (16587859039300359666768187912516882644503139434739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16587859039300359666768187912516882644503139434739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116115013275102517667377315387618178511521976043173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16587859039300359666768187912516882644503139434739 + (37092388209254334722178253499463246152521452500 : Int) * 7) * (116115013275102517667377315387618178511521976043173 : Int) = (16847505756765140009823435687013125367570789602239 : Int) * 7 * 16587859039300359666768187912516882644503139434739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH4)) = N3.frac (16847505756765140009823435687013125367570789602239) (116115013275102517667377315387618178511521976043173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116115013275102517667377315387618178511521976043173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116115013275102517667377315387618178511521976043173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16847505756765140009823435687013125367570789602239 : Int) * 116115013275102517667377315387618178511521976043173 = (16847505756765140009823435687013125367570789602239 : Int) * 116115013275102517667377315387618178511521976043173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH4)) = q11EdgeS000G020082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 3 2 q11EdgeS000G020082E2LogH4 q11EdgeS000G020082E2LogH3 q11EdgeS000G020082E2LogH4_exact hBridge32
theorem q11EdgeS000G020082E2LogH2_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 2 4 = q11EdgeS000G020082E2LogH2 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH2 = N3.frac (48212667962501914559827752117023344758068832894563206677998993819393506912) (237648978168295709566656375390023251909910230503586496395184888515900675185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E2LogH3 = N3.frac (16847505756765140009823435687013125367570789602239) (116115013275102517667377315387618178511521976043173) := rfl
  have hInt19 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116115013275102517667377315387618178511521976043173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47529795633659141913331275078004650381982046100717299279036977703180135037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8106509517808762725625 : Int) * (16847505756765140009823435687013125367570789602239 : Int) * (47529795633659141913331275078004650381982046100717299279036977703180135037 : Int) = (136574465768554529299295407803738875217357358769181479792403223242674375 : Int) * 409333765660865855595769 * 116115013275102517667377315387618178511521976043173 := rfl
  have hBridge23 : ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH3) = N3.frac (136574465768554529299295407803738875217357358769181479792403223242674375) (47529795633659141913331275078004650381982046100717299279036977703180135037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47529795633659141913331275078004650381982046100717299279036977703180135037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237648978168295709566656375390023251909910230503586496395184888515900675185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47529795633659141913331275078004650381982046100717299279036977703180135037 + (136574465768554529299295407803738875217357358769181479792403223242674375 : Int) * 5) * (237648978168295709566656375390023251909910230503586496395184888515900675185 : Int) = (48212667962501914559827752117023344758068832894563206677998993819393506912 : Int) * 5 * 47529795633659141913331275078004650381982046100717299279036977703180135037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH3)) = N3.frac (48212667962501914559827752117023344758068832894563206677998993819393506912) (237648978168295709566656375390023251909910230503586496395184888515900675185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237648978168295709566656375390023251909910230503586496395184888515900675185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237648978168295709566656375390023251909910230503586496395184888515900675185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48212667962501914559827752117023344758068832894563206677998993819393506912 : Int) * 237648978168295709566656375390023251909910230503586496395184888515900675185 = (48212667962501914559827752117023344758068832894563206677998993819393506912 : Int) * 237648978168295709566656375390023251909910230503586496395184888515900675185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH3)) = q11EdgeS000G020082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 2 3 q11EdgeS000G020082E2LogH3 q11EdgeS000G020082E2LogH2 q11EdgeS000G020082E2LogH3_exact hBridge32
theorem q11EdgeS000G020082E2LogH1_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 1 5 = q11EdgeS000G020082E2LogH1 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH1 = N3.frac (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151) (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E2LogH2 = N3.frac (48212667962501914559827752117023344758068832894563206677998993819393506912) (237648978168295709566656375390023251909910230503586496395184888515900675185) := rfl
  have hInt19 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237648978168295709566656375390023251909910230503586496395184888515900675185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8106509517808762725625 : Int) * (48212667962501914559827752117023344758068832894563206677998993819393506912 : Int) * (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) = (78167290343395075652194140426210761385027544133829819599281279038015262182502700627715279404000 : Int) * 409333765660865855595769 * 237648978168295709566656375390023251909910230503586496395184888515900675185 := rfl
  have hBridge23 : ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH2) = N3.frac (78167290343395075652194140426210761385027544133829819599281279038015262182502700627715279404000) (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 + (78167290343395075652194140426210761385027544133829819599281279038015262182502700627715279404000 : Int) * 3) * (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) = (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151 : Int) * 3 * 19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH2)) = N3.frac (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151) (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151 : Int) * 19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 = (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151 : Int) * 19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH2)) = q11EdgeS000G020082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 1 4 q11EdgeS000G020082E2LogH2 q11EdgeS000G020082E2LogH1 q11EdgeS000G020082E2LogH2_exact hBridge32
theorem q11EdgeS000G020082E2LogH0_exact : hsum (q11EdgeS000G020082E2LogY ^ 2) 0 6 = q11EdgeS000G020082E2LogH0 := by
  have hBridge1 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt2 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge6 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge8 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E2LogH0 = N3.frac (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732) (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E2LogH1 = N3.frac (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151) (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453) := rfl
  have hInt19 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8106509517808762725625 : Int) * (6563350699615753856913323785066142277916559038608021605913617073095907818350596578790511114690151 : Int) * (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) = (53205864915151910285251303237247470844194879677960140115266213442933247945553399672795894581437401422670730500102819375 : Int) * 409333765660865855595769 * 19455550227817076343783388933919794549594594483422575358943007382173677668504281634488387505858453 := rfl
  have hBridge23 : ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH1) = N3.frac (53205864915151910285251303237247470844194879677960140115266213442933247945553399672795894581437401422670730500102819375) (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 + (53205864915151910285251303237247470844194879677960140115266213442933247945553399672795894581437401422670730500102819375 : Int) * 1) * (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) = (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732 : Int) * 1 * 7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH1)) = N3.frac (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732) (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732 : Int) * 7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 = (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732 : Int) * 7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082E2LogY ^ 2) * q11EdgeS000G020082E2LogH1)) = q11EdgeS000G020082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 0 5 q11EdgeS000G020082E2LogH1 q11EdgeS000G020082E2LogH0 q11EdgeS000G020082E2LogH1_exact hBridge32
theorem q11EdgeS000G020082E2LogP0_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082E2LogP0 := by
  have hBridge1 : q11EdgeS000G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082E2LogP1_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082E2LogP1 := by
  have hBridge1 : q11EdgeS000G020082E2LogP1 = N3.frac (8106509517808762725625) (409333765660865855595769) := rfl
  have hBridge2 : q11EdgeS000G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt4 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge8 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge10 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8106509517808762725625 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 1 * 409333765660865855595769 := rfl
  have hBridge15 : (q11EdgeS000G020082E2LogP0 * (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8106509517808762725625 : Int) * 409333765660865855595769 = (8106509517808762725625 : Int) * 409333765660865855595769 := rfl
  have hBridge19 : (q11EdgeS000G020082E2LogP0 * (q11EdgeS000G020082E2LogY ^ 2)) = q11EdgeS000G020082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 0 q11EdgeS000G020082E2LogP0 q11EdgeS000G020082E2LogP1 q11EdgeS000G020082E2LogP0_exact hBridge19
theorem q11EdgeS000G020082E2LogP2_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082E2LogP2 := by
  have hBridge1 : q11EdgeS000G020082E2LogP2 = N3.frac (65715496562324058754201941692610379031640625) (167554131710104643098668564772897804489930701361) := rfl
  have hBridge2 : q11EdgeS000G020082E2LogP1 = N3.frac (8106509517808762725625) (409333765660865855595769) := rfl
  have hBridge3 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt4 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge8 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge10 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge9.trans hBridge8
  have hInt11 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167554131710104643098668564772897804489930701361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8106509517808762725625 : Int) * (8106509517808762725625 : Int) * (167554131710104643098668564772897804489930701361 : Int) = (65715496562324058754201941692610379031640625 : Int) * 409333765660865855595769 * 409333765660865855595769 := rfl
  have hBridge15 : (q11EdgeS000G020082E2LogP1 * (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (65715496562324058754201941692610379031640625) (167554131710104643098668564772897804489930701361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167554131710104643098668564772897804489930701361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167554131710104643098668564772897804489930701361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65715496562324058754201941692610379031640625 : Int) * 167554131710104643098668564772897804489930701361 = (65715496562324058754201941692610379031640625 : Int) * 167554131710104643098668564772897804489930701361 := rfl
  have hBridge19 : (q11EdgeS000G020082E2LogP1 * (q11EdgeS000G020082E2LogY ^ 2)) = q11EdgeS000G020082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 1 q11EdgeS000G020082E2LogP1 q11EdgeS000G020082E2LogP2 q11EdgeS000G020082E2LogP1_exact hBridge19
theorem q11EdgeS000G020082E2LogP3_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082E2LogP3 := by
  have hBridge1 : q11EdgeS000G020082E2LogP3 = N3.frac (532723298350009010044550727513586130477954866753122144990478515625) (68585563684933826714763744701305411806611899135234198093848452674141609) := rfl
  have hBridge2 : q11EdgeS000G020082E2LogP2 = N3.frac (65715496562324058754201941692610379031640625) (167554131710104643098668564772897804489930701361) := rfl
  have hBridge3 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt4 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge8 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge10 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge9.trans hBridge8
  have hInt11 : (167554131710104643098668564772897804489930701361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68585563684933826714763744701305411806611899135234198093848452674141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65715496562324058754201941692610379031640625 : Int) * (8106509517808762725625 : Int) * (68585563684933826714763744701305411806611899135234198093848452674141609 : Int) = (532723298350009010044550727513586130477954866753122144990478515625 : Int) * 167554131710104643098668564772897804489930701361 * 409333765660865855595769 := rfl
  have hBridge15 : (q11EdgeS000G020082E2LogP2 * (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (532723298350009010044550727513586130477954866753122144990478515625) (68585563684933826714763744701305411806611899135234198093848452674141609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68585563684933826714763744701305411806611899135234198093848452674141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68585563684933826714763744701305411806611899135234198093848452674141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532723298350009010044550727513586130477954866753122144990478515625 : Int) * 68585563684933826714763744701305411806611899135234198093848452674141609 = (532723298350009010044550727513586130477954866753122144990478515625 : Int) * 68585563684933826714763744701305411806611899135234198093848452674141609 := rfl
  have hBridge19 : (q11EdgeS000G020082E2LogP2 * (q11EdgeS000G020082E2LogY ^ 2)) = q11EdgeS000G020082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 2 q11EdgeS000G020082E2LogP2 q11EdgeS000G020082E2LogP3 q11EdgeS000G020082E2LogP2_exact hBridge19
theorem q11EdgeS000G020082E2LogP4_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082E2LogP4 := by
  have hBridge1 : q11EdgeS000G020082E2LogP4 = N3.frac (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625) (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321) := rfl
  have hBridge2 : q11EdgeS000G020082E2LogP3 = N3.frac (532723298350009010044550727513586130477954866753122144990478515625) (68585563684933826714763744701305411806611899135234198093848452674141609) := rfl
  have hBridge3 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt4 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge8 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge10 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge9.trans hBridge8
  have hInt11 : (68585563684933826714763744701305411806611899135234198093848452674141609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532723298350009010044550727513586130477954866753122144990478515625 : Int) * (8106509517808762725625 : Int) * (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 : Int) = (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625 : Int) * 68585563684933826714763744701305411806611899135234198093848452674141609 * 409333765660865855595769 := rfl
  have hBridge15 : (q11EdgeS000G020082E2LogP3 * (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625) (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625 : Int) * 28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 = (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625 : Int) * 28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 := rfl
  have hBridge19 : (q11EdgeS000G020082E2LogP3 * (q11EdgeS000G020082E2LogY ^ 2)) = q11EdgeS000G020082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 3 q11EdgeS000G020082E2LogP3 q11EdgeS000G020082E2LogP4 q11EdgeS000G020082E2LogP3_exact hBridge19
theorem q11EdgeS000G020082E2LogP5_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082E2LogP5 := by
  have hBridge1 : q11EdgeS000G020082E2LogP5 = N3.frac (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625) (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849) := rfl
  have hBridge2 : q11EdgeS000G020082E2LogP4 = N3.frac (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625) (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321) := rfl
  have hBridge3 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt4 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge8 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge10 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge9.trans hBridge8
  have hInt11 : (28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4318526488432825183739392418785098562581209484134199219839756721259141547094879150390625 : Int) * (8106509517808762725625 : Int) * (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 : Int) = (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625 : Int) * 28074387053127094291173721405367668902733902573481349724304483956960573836225514624081367252321 * 409333765660865855595769 := rfl
  have hBridge15 : (q11EdgeS000G020082E2LogP4 * (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625) (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625 : Int) * 11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 = (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625 : Int) * 11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 := rfl
  have hBridge19 : (q11EdgeS000G020082E2LogP4 * (q11EdgeS000G020082E2LogY ^ 2)) = q11EdgeS000G020082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 4 q11EdgeS000G020082E2LogP4 q11EdgeS000G020082E2LogP5 q11EdgeS000G020082E2LogP4_exact hBridge19
theorem q11EdgeS000G020082E2LogP6_exact : (q11EdgeS000G020082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082E2LogP6 := by
  have hBridge1 : q11EdgeS000G020082E2LogP6 = N3.frac (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625) (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881) := rfl
  have hBridge2 : q11EdgeS000G020082E2LogP5 = N3.frac (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625) (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849) := rfl
  have hBridge3 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hInt4 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge8 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge10 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge9.trans hBridge8
  have hInt11 : (11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35008176081389951020649350020999263517645692533111995098602438230166297396397198234182609592228031158447265625 : Int) * (8106509517808762725625 : Int) * (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 : Int) = (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625 : Int) * 11491794571077172349907762744576855310077870060262953136154593338891676959392374222260034532433034899413450486003029849 * 409333765660865855595769 := rfl
  have hBridge15 : (q11EdgeS000G020082E2LogP5 * (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625) (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625 : Int) * 4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 = (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625 : Int) * 4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 := rfl
  have hBridge19 : (q11EdgeS000G020082E2LogP5 * (q11EdgeS000G020082E2LogY ^ 2)) = q11EdgeS000G020082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2LogY ^ 2) 5 q11EdgeS000G020082E2LogP5 q11EdgeS000G020082E2LogP6 q11EdgeS000G020082E2LogP5_exact hBridge19
def q11EdgeS000G020082E2LogPositive : QI := ⟨((-987420090887 : Rat) / 549755813888), ((-987420090867 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082E2LogPositive_exact : logPos q11EdgeS000G020082E2LogArgument q11EdgeS000G020082E2LogK = q11EdgeS000G020082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082E2LogArgument q11EdgeS000G020082E2LogK q11EdgeS000G020082E2LogDown q11EdgeS000G020082E2LogUp q11EdgeS000G020082E2LogY q11EdgeS000G020082E2LogH0 q11EdgeS000G020082E2LogP6 q11EdgeS000G020082E2LogPositive
    q11EdgeS000G020082E2LogDown_exact q11EdgeS000G020082E2LogUp_exact q11EdgeS000G020082E2LogY_exact q11EdgeS000G020082E2LogH0_exact q11EdgeS000G020082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2LogDown = N3.frac (364914063669) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082E2LogUp = N3.frac (1459656254677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082E2LogY = N3.frac (90036156725) (639791970613) := rfl
  have hBridge7 : q11EdgeS000G020082E2LogH0 = N3.frac (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732) (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357) := rfl
  have hBridge8 : q11EdgeS000G020082E2LogP6 = N3.frac (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625) (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (364914063669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364914063668 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (639791970613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639791970612 rfl
  have hInt15 : (0 : Int) * 639791970613 ≤ (90036156725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90036156725 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G020082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90036156725 : Int) * (8017019502671632348771330885229008200728158831440186663470399397294865380804468735698999825557530586716191917300202504732 : Int) * (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) = (721821624409924646365555408769311969877070767668241503895475712533186040463887953667757750719645484409560258561219271590287906122700 : Int) * 639791970613 * 7963813637756480438486079581991760729883963951762226523355133183851932132858915336026203930976093185293521186800099685357 := rfl
  have hBridge21 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0) = N3.frac (721821624409924646365555408769311969877070767668241503895475712533186040463887953667757750719645484409560258561219271590287906122700) (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (721821624409924646365555408769311969877070767668241503895475712533186040463887953667757750719645484409560258561219271590287906122700 : Int) * (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) = (1443643248819849292731110817538623939754141535336483007790951425066372080927775907335515501439290968819120517122438543180575812245400 : Int) * 1 * 5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) = N3.frac (1443643248819849292731110817538623939754141535336483007790951425066372080927775907335515501439290968819120517122438543180575812245400) (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3009568343445861996285577305811727107136790494520620719870849802427075336772809153430533997539992329835939766665062747485616976686718987534189415357314053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90036156725 : Int) * (283794112604912712443802688091040298536153719302376981469798386631575074907846204776861458474282988197910906027922689914703369140625 : Int) * (3009568343445861996285577305811727107136790494520620719870849802427075336772809153430533997539992329835939766665062747485616976686718987534189415357314053 : Int) = (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * 639791970613 * 4703979545980113715087370662784606206998544995227921722425077930534987123009471417757443905484901937380825331475505732419761321345444985108881 := rfl
  have hBridge31 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) = N3.frac (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125) (3009568343445861996285577305811727107136790494520620719870849802427075336772809153430533997539992329835939766665062747485616976686718987534189415357314053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (639791970613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90036156725 : Int) * (90036156725 : Int) * (409333765660865855595769 : Int) = (8106509517808762725625 : Int) * 639791970613 * 639791970613 := rfl
  have hBridge36 : (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) = N3.frac (8106509517808762725625) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G020082E2LogY ^ 2) = (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogY) := pow_two q11EdgeS000G020082E2LogY
  have hBridge38 : (q11EdgeS000G020082E2LogY ^ 2) = N3.frac (8106509517808762725625) (409333765660865855595769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 409333765660865855595769 - (8106509517808762725625 : Int) * 1) * (409333765660865855595769 : Int) = (401227256143057092870144 : Int) * 1 * 409333765660865855595769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2)) = N3.frac (401227256143057092870144) (409333765660865855595769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3009568343445861996285577305811727107136790494520620719870849802427075336772809153430533997539992329835939766665062747485616976686718987534189415357314053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (409333765660865855595769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2949966384195686453721903810576862465210435444493380369290924067741491969160616965424570421869814134996290279747654748819153686241091065592501956329340928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (401227256143057092870144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * 409333765660865855595769 * (2949966384195686453721903810576862465210435444493380369290924067741491969160616965424570421869814134996290279747654748819153686241091065592501956329340928 : Int) = (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * 3009568343445861996285577305811727107136790494520620719870849802427075336772809153430533997539992329835939766665062747485616976686718987534189415357314053 * (401227256143057092870144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))) = N3.frac (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125) (2949966384195686453721903810576862465210435444493380369290924067741491969160616965424570421869814134996290279747654748819153686241091065592501956329340928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2949966384195686453721903810576862465210435444493380369290924067741491969160616965424570421869814134996290279747654748819153686241091065592501956329340928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * (1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 : Int) = (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * 1 * 2949966384195686453721903810576862465210435444493380369290924067741491969160616965424570421869814134996290279747654748819153686241091065592501956329340928 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2)))) = N3.frac (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125) (1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G020082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G020082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G020082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G020082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1459656254677 : Int) * 274877906944 - (364914063669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G020082E2LogUp - q11EdgeS000G020082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1459656254676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (364914063669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1459656254676 : Int) = (1 : Int) * 1099511627776 * (364914063669 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G020082E2LogUp - q11EdgeS000G020082E2LogDown) / q11EdgeS000G020082E2LogDown) = N3.frac (1) (1459656254676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1443643248819849292731110817538623939754141535336483007790951425066372080927775907335515501439290968819120517122438543180575812245400 : Int) * 1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 - (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * 5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841) * (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) = (96538169923003679488407368406768922614117142628506096532141140173390101651264213088381959921954367593489738608102187064588589601387215176813721371988217725 : Int) * 5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 * 1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) = N3.frac (96538169923003679488407368406768922614117142628506096532141140173390101651264213088381959921954367593489738608102187064588589601387215176813721371988217725) (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G020082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((96538169923003679488407368406768922614117142628506096532141140173390101651264213088381959921954367593489738608102187064588589601387215176813721371988217725 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184) * (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 : Int) = (-291810739361436170826611457563396125466421410430196912104985393592450754542314952359659207823516410109628839905589974879700465452045967773912549524930215313194898467682143 : Int) * 340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogK : Rat) * L2.hi)) = N3.frac (-291810739361436170826611457563396125466421410430196912104985393592450754542314952359659207823516410109628839905589974879700465452045967773912549524930215313194898467682143) (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1443643248819849292731110817538623939754141535336483007790951425066372080927775907335515501439290968819120517122438543180575812245400 : Int) * 1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 + (25551731200128218982535076579941195387291924349800471568647188392912638278006455825485941928802622507388431652716794535343809425830841064453125 : Int) * 5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841) * (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) = (96538169934808579302866605576700127994049974897434965581748958038105102688789851972820942513328872764596550206515642488143748676716055131547569943765561475 : Int) * 5095184020894902759950195182131251904902048495525809781393876528125696489289341572341932085605001691610862070924502261399396290413841 * 1474983192097843226860951905288431232605217722246690184645462033870745984580308482712285210934907067498145139873827374409576843120545532796250978164670464 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) = N3.frac (96538169934808579302866605576700127994049974897434965581748958038105102688789851972820942513328872764596550206515642488143748676716055131547569943765561475) (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1459656254676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((96538169934808579302866605576700127994049974897434965581748958038105102688789851972820942513328872764596550206515642488143748676716055131547569943765561475 : Int) * 1459656254676 + (1 : Int) * 340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184) * (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) = (96538169935042004889392956382109047747608060129553280252380311161678474517941445472540619700897745473259233456003571343108949420159131934336595708040163459 : Int) * 340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 * 1459656254676 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogUp - q11EdgeS000G020082E2LogDown) / q11EdgeS000G020082E2LogDown)) = N3.frac (96538169935042004889392956382109047747608060129553280252380311161678474517941445472540619700897745473259233456003571343108949420159131934336595708040163459) (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G020082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((96538169935042004889392956382109047747608060129553280252380311161678474517941445472540619700897745473259233456003571343108949420159131934336595708040163459 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184) * (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 : Int) = (-291810739355695849952393589079154673015809553411052822137050505291647889912265944193521947984335687082261673148445392667110927640430749073508996950613006170401337520326817 : Int) * 340721117374601785404879890121627614731805293838985432653101729824142322438051259506537883725963532592071527310854123488612250760846018075933975956038877184 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogUp - q11EdgeS000G020082E2LogDown) / q11EdgeS000G020082E2LogDown)) + ((q11EdgeS000G020082E2LogK : Rat) * L2.lo)) = N3.frac (-291810739355695849952393589079154673015809553411052822137050505291647889912265944193521947984335687082261673148445392667110927640430749073508996950613006170401337520326817) (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1974840181774 : Int) * 162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 ≤ (-291810739361436170826611457563396125466421410430196912104985393592450754542314952359659207823516410109628839905589974879700465452045967773912549524930215313194898467682143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120196680726485287136738923101103145294574425448709994624197912211161375047420720118702681713382764583949558260296540871755391263403212140912174171523534659758820301996032 rfl
  have hInt114 : (-291810739361436170826611457563396125466421410430196912104985393592450754542314952359659207823516410109628839905589974879700465452045967773912549524930215313194898467682143 : Int) * 1099511627776 < ((-1974840181774 : Int)+1) * 162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42271808622213226564165870696212268529414152317224678996551432530727778641988182767944487269105644740730544713095050910152763587006304229829658540668465340241179698003967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogK : Rat) * L2.hi))) = N3.frac (-1974840181774) 1099511627776 := root129_rdn_cert (-1974840181774 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1974840181734 : Int)-1) * 162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 < (-291810739355695849952393589079154673015809553411052822137050505291647889912265944193521947984335687082261673148445392667110927640430749073508996950613006170401337520326817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95475144495083180774861153592549164444309447511538404211469884346445392564368715561331849457414917686700408641802860773887305152377432762690534758413351817877952825131007 rfl
  have hInt118 : (-291810739355695849952393589079154673015809553411052822137050505291647889912265944193521947984335687082261673148445392667110927640430749073508996950613006170401337520326817 : Int) * 1099511627776 ≤ (-1974840181734 : Int) * 162468489348698513700904793797315413823988577765934673620749344741889153689408902886647168982488409324680102973391591781908154850409516370741832712192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66993344853615332926043640204766249379679130254396269409279460395443761125040187325315319525073491637979694331588731008020849698032083608051297953778648182122047174868992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogUp - q11EdgeS000G020082E2LogDown) / q11EdgeS000G020082E2LogDown)) + ((q11EdgeS000G020082E2LogK : Rat) * L2.lo))) = N3.frac (-1974840181734) 1099511627776 := root129_rup_cert (-1974840181734 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G020082E2LogPositive.lo = N3.frac (-987420090887) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G020082E2LogPositive.hi = N3.frac (-987420090867) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1974840181774 : Int) * 549755813888 = (-987420090887 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogK : Rat) * L2.hi))) = q11EdgeS000G020082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1974840181734 : Int) * 549755813888 = (-987420090867 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082E2LogY * q11EdgeS000G020082E2LogP6) / ((1 : Rat) - (q11EdgeS000G020082E2LogY ^ 2))))) + ((q11EdgeS000G020082E2LogUp - q11EdgeS000G020082E2LogDown) / q11EdgeS000G020082E2LogDown)) + ((q11EdgeS000G020082E2LogK : Rat) * L2.lo))) = q11EdgeS000G020082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G020082E2LogValue : QI := ⟨((-987420090887 : Rat) / 549755813888), ((-987420090867 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082E2LogValue_exact : logI q11EdgeS000G020082E2LogArgument = q11EdgeS000G020082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082E2LogArgument q11EdgeS000G020082E2LogK q11EdgeS000G020082E2LogPositive q11EdgeS000G020082E2LogValue q11EdgeS000G020082E2LogK_exact q11EdgeS000G020082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2LogArgument = N3.frac (4150644434525135209729060009375808154045601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (4150644434525135209729060009375808154045601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4150644434525135209729060009375808154045600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082E2LogPositive.lo = N3.frac (-987420090887) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G020082E2LogPositive.hi = N3.frac (-987420090867) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G020082E2LogValue.lo = N3.frac (-987420090887) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G020082E2LogValue.hi = N3.frac (-987420090867) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-987420090887 : Int) * 549755813888 = (-987420090887 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G020082E2LogPositive.lo = q11EdgeS000G020082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-987420090867 : Int) * 549755813888 = (-987420090867 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G020082E2LogPositive.hi = q11EdgeS000G020082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082E2AtanMagnitude : Rat := ((2029341675339595178449 : Rat) / 180046658550000000000)
def q11EdgeS000G020082E2AtanReduced : Rat := ((180046658550000000000 : Rat) / 2029341675339595178449)
def q11EdgeS000G020082E2AtanRatio : Rat := ((180046658550000000000 : Rat) / 2029341675339595178449)
def q11EdgeS000G020082E2AtanDown : Rat := ((97550549039 : Rat) / 1099511627776)
def q11EdgeS000G020082E2AtanUp : Rat := ((6096909315 : Rat) / 68719476736)
def q11EdgeS000G020082E2AtanIndex : Nat := 0
theorem q11EdgeS000G020082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082E2AtanArgument = q11EdgeS000G020082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082E2AtanArgument = N3.frac (2029341675339595178449) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (2029341675339595178449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029341675339595178449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082E2AtanMagnitude = N3.frac (2029341675339595178449) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2029341675339595178449 : Int) * 180046658550000000000 = (2029341675339595178449 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082E2AtanArgument = q11EdgeS000G020082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082E2AtanMagnitude = q11EdgeS000G020082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G020082E2AtanMagnitude = N3.frac (2029341675339595178449) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (2029341675339595178449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849295016789595178448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (2029341675339595178449 : Int) = (180046658550000000000 : Int) * 1 * (2029341675339595178449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082E2AtanMagnitude) = N3.frac (180046658550000000000) (2029341675339595178449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082E2AtanReduced = N3.frac (180046658550000000000) (2029341675339595178449) := rfl
  have hInt14 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 2029341675339595178449 = (180046658550000000000 : Int) * 2029341675339595178449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082E2AtanMagnitude) = q11EdgeS000G020082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082E2AtanIndex_exact : atIdx q11EdgeS000G020082E2AtanReduced = q11EdgeS000G020082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G020082E2AtanReduced = N3.frac (180046658550000000000) (2029341675339595178449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2029341675339595178449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029341675339595178448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 2029341675339595178449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588968406939595178448 rfl
  have hBridge13 : q11EdgeS000G020082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082E2AtanIndex]
theorem q11EdgeS000G020082E2AtanRatio_exact : (q11EdgeS000G020082E2AtanReduced - (q11EdgeS000G020082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082E2AtanReduced * ((q11EdgeS000G020082E2AtanIndex : Rat) / 4)) = q11EdgeS000G020082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G020082E2AtanReduced = N3.frac (180046658550000000000) (2029341675339595178449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 2029341675339595178449) * (2029341675339595178449 : Int) = (180046658550000000000 : Int) * 2029341675339595178449 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082E2AtanReduced - ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (2029341675339595178449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2029341675339595178449 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082E2AtanReduced * ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082E2AtanReduced * ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (2029341675339595178449 : Int) = (180046658550000000000 : Int) * 2029341675339595178449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082E2AtanReduced - ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082E2AtanReduced * ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (2029341675339595178449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082E2AtanRatio = N3.frac (180046658550000000000) (2029341675339595178449) := rfl
  have hInt35 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2029341675339595178449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 2029341675339595178449 = (180046658550000000000 : Int) * 2029341675339595178449 := rfl
  have hBridge38 : ((q11EdgeS000G020082E2AtanReduced - ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082E2AtanReduced * ((q11EdgeS000G020082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082E2AtanDown_exact : rdn q11EdgeS000G020082E2AtanRatio = q11EdgeS000G020082E2AtanDown := by
  have hBridge1 : q11EdgeS000G020082E2AtanRatio = N3.frac (180046658550000000000) (2029341675339595178449) := rfl
  have hInt2 : 0 < (2029341675339595178449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97550549039 : Int) * 2029341675339595178449 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 838571451102869539489 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((97550549039 : Int)+1) * 2029341675339595178449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190770224236725638959 rfl
  have hBridge5 : (rdn q11EdgeS000G020082E2AtanRatio) = N3.frac (97550549039) 1099511627776 := root129_rdn_cert (97550549039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97550549039 : Int) * 1099511627776 = (97550549039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082E2AtanRatio) = q11EdgeS000G020082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082E2AtanUp_exact : rup q11EdgeS000G020082E2AtanRatio = q11EdgeS000G020082E2AtanUp := by
  have hBridge1 : q11EdgeS000G020082E2AtanRatio = N3.frac (180046658550000000000) (2029341675339595178449) := rfl
  have hInt2 : 0 < (2029341675339595178449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97550549040 : Int)-1) * 2029341675339595178449 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838571451102869539488 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (97550549040 : Int) * 2029341675339595178449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1190770224236725638960 rfl
  have hBridge5 : (rup q11EdgeS000G020082E2AtanRatio) = N3.frac (97550549040) 1099511627776 := root129_rup_cert (97550549040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082E2AtanUp = N3.frac (6096909315) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97550549040 : Int) * 68719476736 = (6096909315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082E2AtanRatio) = q11EdgeS000G020082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082E2AtanH0 : Rat := ((8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G020082E2AtanH1 : Rat := ((2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G020082E2AtanH2 : Rat := ((1217582526818857482141538793746720485262855123634809029212343782011516486693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G020082E2AtanH3 : Rat := ((143808538307639094438365000107027092147012567554815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G020082E2AtanH4 : Rat := ((13212539029200627827356247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G020082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082E2AtanP1 : Rat := ((9516109617810343823521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G020082E2AtanP2 : Rat := ((90556342258182527993826134915232633592837441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G020082E2AtanP3 : Rat := ((861744079516816024212992536175619431974344444148584416459345249761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G020082E2AtanP4 : Rat := ((8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G020082E2AtanP5 : Rat := ((78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G020082E2AtanP6 : Rat := ((742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G020082E2AtanH6_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 6 0 = q11EdgeS000G020082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082E2AtanH5_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 5 1 = q11EdgeS000G020082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9516109617810343823521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH6)) = q11EdgeS000G020082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E2AtanDown ^ 2) 5 0 q11EdgeS000G020082E2AtanH6 q11EdgeS000G020082E2AtanH5 q11EdgeS000G020082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_610af69f99bb4964 : q11EdgeS000G020082E2AtanH4 = N3.frac (13212539029200627827356247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanH4_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 4 2 = q11EdgeS000G020082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH4 = N3.frac (13212539029200627827356247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_610af69f99bb4964
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9516109617810343823521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9516109617810343823521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH5) = N3.frac (-9516109617810343823521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9516109617810343823521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212539029200627827356247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH5)) = N3.frac (13212539029200627827356247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212539029200627827356247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212539029200627827356247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH5)) = q11EdgeS000G020082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E2AtanDown ^ 2) 4 1 q11EdgeS000G020082E2AtanH5 q11EdgeS000G020082E2AtanH4 q11EdgeS000G020082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4c7fe6e27077144 : q11EdgeS000G020082E2AtanH3 = N3.frac (143808538307639094438365000107027092147012567554815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanH3_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 3 3 = q11EdgeS000G020082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH3 = N3.frac (143808538307639094438365000107027092147012567554815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4c7fe6e27077144
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E2AtanH4 = N3.frac (13212539029200627827356247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_610af69f99bb4964
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9516109617810343823521 : Int) * (13212539029200627827356247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-125731969731470637685685475983560971274964885687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH4) = N3.frac (-125731969731470637685685475983560971274964885687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-125731969731470637685685475983560971274964885687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143808538307639094438365000107027092147012567554815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH4)) = N3.frac (143808538307639094438365000107027092147012567554815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143808538307639094438365000107027092147012567554815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143808538307639094438365000107027092147012567554815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH4)) = q11EdgeS000G020082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E2AtanDown ^ 2) 3 2 q11EdgeS000G020082E2AtanH4 q11EdgeS000G020082E2AtanH3 q11EdgeS000G020082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45b257341fae19ea : q11EdgeS000G020082E2AtanH2 = N3.frac (1217582526818857482141538793746720485262855123634809029212343782011516486693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanH2_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 2 4 = q11EdgeS000G020082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH2 = N3.frac (1217582526818857482141538793746720485262855123634809029212343782011516486693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45b257341fae19ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E2AtanH3 = N3.frac (143808538307639094438365000107027092147012567554815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4c7fe6e27077144
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9516109617810343823521 : Int) * (143808538307639094438365000107027092147012567554815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1368497814512571651937274853624409241118243379998981753185863096853803615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH3) = N3.frac (-1368497814512571651937274853624409241118243379998981753185863096853803615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1368497814512571651937274853624409241118243379998981753185863096853803615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217582526818857482141538793746720485262855123634809029212343782011516486693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH3)) = N3.frac (1217582526818857482141538793746720485262855123634809029212343782011516486693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217582526818857482141538793746720485262855123634809029212343782011516486693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217582526818857482141538793746720485262855123634809029212343782011516486693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH3)) = q11EdgeS000G020082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E2AtanDown ^ 2) 2 3 q11EdgeS000G020082E2AtanH3 q11EdgeS000G020082E2AtanH2 q11EdgeS000G020082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_978c7db60a05328b : q11EdgeS000G020082E2AtanH1 = N3.frac (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanH1_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 1 5 = q11EdgeS000G020082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH1 = N3.frac (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_978c7db60a05328b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E2AtanH2 = N3.frac (1217582526818857482141538793746720485262855123634809029212343782011516486693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45b257341fae19ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9516109617810343823521 : Int) * (1217582526818857482141538793746720485262855123634809029212343782011516486693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11586648793938750582994256567395099793444030098181288752449334923130528487098431836863334336906053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH2) = N3.frac (-11586648793938750582994256567395099793444030098181288752449334923130528487098431836863334336906053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11586648793938750582994256567395099793444030098181288752449334923130528487098431836863334336906053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH2)) = N3.frac (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH2)) = q11EdgeS000G020082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E2AtanDown ^ 2) 1 4 q11EdgeS000G020082E2AtanH2 q11EdgeS000G020082E2AtanH1 q11EdgeS000G020082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2945f8ed53e432e6 : q11EdgeS000G020082E2AtanH0 = N3.frac (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanH0_exact : hsum (-q11EdgeS000G020082E2AtanDown ^ 2) 0 6 = q11EdgeS000G020082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge8 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (-9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E2AtanH0 = N3.frac (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2945f8ed53e432e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E2AtanH1 = N3.frac (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_978c7db60a05328b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9516109617810343823521 : Int) * (2455478377694712394583255814058437592572679693223752660536383722111533254789541403439657876074839227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23366601406305992645297094762823686940404172743443870079451386561902866704628351669589704060731000564086153265752536058267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH1) = N3.frac (-23366601406305992645297094762823686940404172743443870079451386561902866704628351669589704060731000564086153265752536058267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23366601406305992645297094762823686940404172743443870079451386561902866704628351669589704060731000564086153265752536058267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH1)) = N3.frac (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082E2AtanDown ^ 2)) * q11EdgeS000G020082E2AtanH1)) = q11EdgeS000G020082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E2AtanDown ^ 2) 0 5 q11EdgeS000G020082E2AtanH1 q11EdgeS000G020082E2AtanH0 q11EdgeS000G020082E2AtanH1_exact hBridge33
theorem q11EdgeS000G020082E2AtanP0_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf1f1a953b6277c1 : q11EdgeS000G020082E2AtanP1 = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanP1_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP1 = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf1f1a953b6277c1
  have hBridge2 : q11EdgeS000G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge10 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9516109617810343823521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E2AtanP0 * (q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9516109617810343823521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9516109617810343823521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E2AtanP0 * (q11EdgeS000G020082E2AtanDown ^ 2)) = q11EdgeS000G020082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2AtanDown ^ 2) 0 q11EdgeS000G020082E2AtanP0 q11EdgeS000G020082E2AtanP1 q11EdgeS000G020082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70664986b7b3bbbc : q11EdgeS000G020082E2AtanP2 = N3.frac (90556342258182527993826134915232633592837441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanP2_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP2 = N3.frac (90556342258182527993826134915232633592837441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70664986b7b3bbbc
  have hBridge2 : q11EdgeS000G020082E2AtanP1 = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf1f1a953b6277c1
  have hBridge3 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge10 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9516109617810343823521 : Int) * (9516109617810343823521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (90556342258182527993826134915232633592837441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E2AtanP1 * (q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (90556342258182527993826134915232633592837441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90556342258182527993826134915232633592837441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (90556342258182527993826134915232633592837441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E2AtanP1 * (q11EdgeS000G020082E2AtanDown ^ 2)) = q11EdgeS000G020082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2AtanDown ^ 2) 1 q11EdgeS000G020082E2AtanP1 q11EdgeS000G020082E2AtanP2 q11EdgeS000G020082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c930f49c0f76122 : q11EdgeS000G020082E2AtanP3 = N3.frac (861744079516816024212992536175619431974344444148584416459345249761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanP3_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP3 = N3.frac (861744079516816024212992536175619431974344444148584416459345249761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c930f49c0f76122
  have hBridge2 : q11EdgeS000G020082E2AtanP2 = N3.frac (90556342258182527993826134915232633592837441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70664986b7b3bbbc
  have hBridge3 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge10 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90556342258182527993826134915232633592837441 : Int) * (9516109617810343823521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (861744079516816024212992536175619431974344444148584416459345249761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E2AtanP2 * (q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (861744079516816024212992536175619431974344444148584416459345249761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (861744079516816024212992536175619431974344444148584416459345249761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (861744079516816024212992536175619431974344444148584416459345249761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E2AtanP2 * (q11EdgeS000G020082E2AtanDown ^ 2)) = q11EdgeS000G020082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2AtanDown ^ 2) 2 q11EdgeS000G020082E2AtanP2 q11EdgeS000G020082E2AtanP3 q11EdgeS000G020082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab3ae0b89ec8b0fb : q11EdgeS000G020082E2AtanP4 = N3.frac (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanP4_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP4 = N3.frac (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab3ae0b89ec8b0fb
  have hBridge2 : q11EdgeS000G020082E2AtanP3 = N3.frac (861744079516816024212992536175619431974344444148584416459345249761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c930f49c0f76122
  have hBridge3 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge10 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (861744079516816024212992536175619431974344444148584416459345249761 : Int) * (9516109617810343823521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E2AtanP3 * (q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E2AtanP3 * (q11EdgeS000G020082E2AtanDown ^ 2)) = q11EdgeS000G020082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2AtanDown ^ 2) 3 q11EdgeS000G020082E2AtanP3 q11EdgeS000G020082E2AtanP4 q11EdgeS000G020082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16a0d5ce239a79af : q11EdgeS000G020082E2AtanP5 = N3.frac (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanP5_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP5 = N3.frac (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16a0d5ce239a79af
  have hBridge2 : q11EdgeS000G020082E2AtanP4 = N3.frac (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab3ae0b89ec8b0fb
  have hBridge3 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge10 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8200451123181094673525204485126710564193122823479539981253915752247221486280537451428481 : Int) * (9516109617810343823521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E2AtanP4 * (q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E2AtanP4 * (q11EdgeS000G020082E2AtanDown ^ 2)) = q11EdgeS000G020082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2AtanDown ^ 2) 4 q11EdgeS000G020082E2AtanP4 q11EdgeS000G020082E2AtanP5 q11EdgeS000G020082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_404a68f8430c3fe4 : q11EdgeS000G020082E2AtanP6 = N3.frac (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanP6_exact : (q11EdgeS000G020082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G020082E2AtanP6 = N3.frac (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_404a68f8430c3fe4
  have hBridge2 : q11EdgeS000G020082E2AtanP5 = N3.frac (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16a0d5ce239a79af
  have hBridge3 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97550549039 : Int) * (97550549039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9516109617810343823521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E2AtanDown ^ 2) = (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanDown) := pow_two q11EdgeS000G020082E2AtanDown
  have hBridge10 : (q11EdgeS000G020082E2AtanDown ^ 2) = N3.frac (9516109617810343823521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78036391803687251573076320907052525277734628760529602081377968990591060501752480408708353595039169116817101601 : Int) * (9516109617810343823521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E2AtanP5 * (q11EdgeS000G020082E2AtanDown ^ 2)) = N3.frac (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E2AtanP5 * (q11EdgeS000G020082E2AtanDown ^ 2)) = q11EdgeS000G020082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E2AtanDown ^ 2) 5 q11EdgeS000G020082E2AtanP5 q11EdgeS000G020082E2AtanP6 q11EdgeS000G020082E2AtanP5_exact hBridge19
def q11EdgeS000G020082E2AtanSeries : QI := ⟨((13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Rat) / (45045 * 2 ^ 520)), ((13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082E2AtanShifted : QI := ⟨((13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Rat) / (45045 * 2 ^ 520)), ((13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082E2AtanPositive : QI := ⟨((4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G020082E2AtanValue : QI := ⟨((1629813032753 : Rat) / 1099511627776), ((1629813032755 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e0059ca473889c9 : q11EdgeS000G020082E2AtanSeries.lo = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd04c51b7befae52 : q11EdgeS000G020082E2AtanSeries.hi = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanSeries_exact : atser q11EdgeS000G020082E2AtanRatio = q11EdgeS000G020082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082E2AtanRatio q11EdgeS000G020082E2AtanDown q11EdgeS000G020082E2AtanUp q11EdgeS000G020082E2AtanH0 q11EdgeS000G020082E2AtanP6 q11EdgeS000G020082E2AtanSeries
    q11EdgeS000G020082E2AtanDown_exact q11EdgeS000G020082E2AtanUp_exact q11EdgeS000G020082E2AtanH0_exact q11EdgeS000G020082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2AtanDown = N3.frac (97550549039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082E2AtanUp = N3.frac (6096909315) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G020082E2AtanH0 = N3.frac (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2945f8ed53e432e6
  have hBridge7 : q11EdgeS000G020082E2AtanP6 = N3.frac (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_404a68f8430c3fe4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97550549039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97550549039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (97550549039 : Int) * (8924129226164832270512462836227612457612026399409815601878783283851441143583726387722131445054946585361318337619817528489573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (870553705707365592301835719566086734812169290111789817529023549265003466067986541187846111036436500924814884027671968351153870536670347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanH0) = N3.frac (870553705707365592301835719566086734812169290111789817529023549265003466067986541187846111036436500924814884027671968351153870536670347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97550549039 : Int) * (742602858582284538862832708724391186743754630909938517898777158162819876539164557011625999889527132761409503335222707629995470557121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) = N3.frac (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) / (13 : Rat)) = N3.frac (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((870553705707365592301835719566086734812169290111789817529023549265003466067986541187846111036436500924814884027671968351153870536670347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanH0) - ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) / (13 : Rat))) = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((870553705707365592301835719566086734812169290111789817529023549265003466067986541187846111036436500924814884027671968351153870536670347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (72441316572632729924990263446871925597866042849563302582759640405495219512857697722853333395350725146962941241863276796646232617930312761156719 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13681653078481036182031020458771039057493960525311169778736057943899655151287787025729502139118146722265527729581463095369699676909173202459494518504809668551271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanH0) + ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) / (13 : Rat))) = N3.frac (13681653078481036182031020458771039057493960525311169778736057943899655151287787025729502139118146722265527729581463095369699676909173202459494518504809668551271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6096909315 : Int) * 1099511627776 - (97550549039 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G020082E2AtanUp - q11EdgeS000G020082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13681653078481036182031020458771039057493960525311169778736057943899655151287787025729502139118146722265527729581463095369699676909173202459494518504809668551271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanH0) + ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G020082E2AtanUp - q11EdgeS000G020082E2AtanDown)) = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082E2AtanSeries.lo = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e0059ca473889c9
  have hBridge52 : q11EdgeS000G020082E2AtanSeries.hi = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd04c51b7befae52
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanH0) - ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) / (13 : Rat))) = q11EdgeS000G020082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanH0) + ((q11EdgeS000G020082E2AtanDown * q11EdgeS000G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G020082E2AtanUp - q11EdgeS000G020082E2AtanDown)) = q11EdgeS000G020082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_571256c1f9060b70 : q11EdgeS000G020082E2AtanShifted.lo = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c9c547cb54afd99 : q11EdgeS000G020082E2AtanShifted.hi = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanShifted_exact : atanS q11EdgeS000G020082E2AtanReduced = q11EdgeS000G020082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082E2AtanReduced q11EdgeS000G020082E2AtanRatio q11EdgeS000G020082E2AtanIndex q11EdgeS000G020082E2AtanSeries q11EdgeS000G020082E2AtanShifted
    q11EdgeS000G020082E2AtanIndex_exact q11EdgeS000G020082E2AtanRatio_exact q11EdgeS000G020082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2AtanSeries.lo = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e0059ca473889c9
  have hBridge5 : q11EdgeS000G020082E2AtanSeries.hi = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd04c51b7befae52
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082E2AtanSeries.lo) = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082E2AtanSeries.hi) = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082E2AtanShifted.lo = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_571256c1f9060b70
  have hBridge17 : q11EdgeS000G020082E2AtanShifted.hi = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c9c547cb54afd99
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082E2AtanSeries.lo) = q11EdgeS000G020082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082E2AtanSeries.hi) = q11EdgeS000G020082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ad86fb0ef0a39076 : q11EdgeS000G020082E2AtanPositive.lo = N3.frac (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d825878138928b9 : q11EdgeS000G020082E2AtanPositive.hi = N3.frac (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E2AtanPositive_exact : atanP q11EdgeS000G020082E2AtanMagnitude = q11EdgeS000G020082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082E2AtanMagnitude q11EdgeS000G020082E2AtanReduced q11EdgeS000G020082E2AtanShifted q11EdgeS000G020082E2AtanPositive
    q11EdgeS000G020082E2AtanReduced_exact q11EdgeS000G020082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2AtanMagnitude = N3.frac (2029341675339595178449) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (2029341675339595178449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849295016789595178448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082E2AtanShifted.lo = N3.frac (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_571256c1f9060b70
  have hBridge24 : q11EdgeS000G020082E2AtanShifted.hi = N3.frac (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c9c547cb54afd99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13681653078621655345480004328833623104709993701553615382072401569390105876534111895704638481476465910678022725422357499482063438237498656523968059316431509529191 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082E2AtanShifted.hi) = N3.frac (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13681653078480534163707172113952658874968273702866776567059110470212756626979776943858278035272927348665097949056194642186893564400972444067452261437374852488601 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082E2AtanShifted.lo) = N3.frac (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082E2AtanPositive.lo = N3.frac (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad86fb0ef0a39076
  have hBridge46 : q11EdgeS000G020082E2AtanPositive.hi = N3.frac (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d825878138928b9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082E2AtanShifted.hi) = q11EdgeS000G020082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082E2AtanShifted.lo) = q11EdgeS000G020082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082E2AtanValue_exact : atanI q11EdgeS000G020082E2AtanArgument = q11EdgeS000G020082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082E2AtanArgument q11EdgeS000G020082E2AtanMagnitude q11EdgeS000G020082E2AtanPositive q11EdgeS000G020082E2AtanValue
    q11EdgeS000G020082E2AtanMagnitude_exact q11EdgeS000G020082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2AtanArgument = N3.frac (2029341675339595178449) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (2029341675339595178449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029341675339595178449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082E2AtanPositive.lo = N3.frac (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad86fb0ef0a39076
  have hBridge10 : q11EdgeS000G020082E2AtanPositive.hi = N3.frac (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d825878138928b9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1629813032753 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 462973149105069183410474971221367554816888795756123352611723620422757100503637363576435442454279081784586633657945596596161152513520192961399590413400684480112748749737951232 rfl
  have hInt13 : (4371317772750859927043025039491505764370391382626747567015933815771876452906220728018809841550390336686075471297319232249468644334059558109512794279976843398529003752337405557 : Int) * 1099511627776 < ((1629813032753 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2486024449548565027284407626650616521415084023524073716233773573095049836677333942917902583722127973392647180072573271376042673908667957640344080091868153919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G020082E2AtanPositive.lo) = N3.frac (1629813032753) 1099511627776 := root129_rdn_cert (1629813032753 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1629813032755 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 473501252636306973751893821758515831743134148926301371498776539960559474131668987556304129784859249109845597775682634743099418813395535453829442527316928185878453218101428223 rfl
  have hInt17 : (4371317772753551599988922985684865568834161663510982800488625263638597362596501050439767262432499160542096904629765347902841421408932516303906356554007047171873682493047343499 : Int) * 1099511627776 ≤ (1629813032755 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2475496346017327236942988776113468244488838670353895697346720653557247463049302318938033896391547806067388215954836233229104407608792615147914227977951910214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G020082E2AtanPositive.hi) = N3.frac (1629813032755) 1099511627776 := root129_rup_cert (1629813032755 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082E2AtanValue.lo = N3.frac (1629813032753) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082E2AtanValue.hi = N3.frac (1629813032755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629813032753 : Int) * 1099511627776 = (1629813032753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082E2AtanPositive.lo) = q11EdgeS000G020082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629813032755 : Int) * 1099511627776 = (1629813032755 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082E2AtanPositive.hi) = q11EdgeS000G020082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082E2 : EV := ⟨⟨((-394068073507 : Rat) / 549755813888), ((-788136147005 : Rat) / 1099511627776)⟩, ⟨((-987420090887 : Rat) / 1099511627776), ((-987420090867 : Rat) / 1099511627776)⟩, ⟨((1629813032753 : Rat) / 1099511627776), ((1629813032755 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082E2AtU_exact : edge q11EdgeS000G020082E2U q11EdgeS000G020082Y = q11EdgeS000G020082E2 := by
  refine q11Edge082_exact q11EdgeS000G020082E2U q11EdgeS000G020082Y q11EdgeS000G020082E2LogArgument q11EdgeS000G020082E2AtanArgument q11EdgeS000G020082E2LogValue q11EdgeS000G020082E2AtanValue q11EdgeS000G020082E2
    q11EdgeS000G020082E2LogArgument_exact q11EdgeS000G020082E2AtanArgument_exact q11EdgeS000G020082E2LogValue_exact q11EdgeS000G020082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E2U = N3.frac (2029341675339595178449) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (2029341675339595178449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029341675339595178449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082E2LogValue.lo = N3.frac (-987420090887) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G020082E2LogValue.hi = N3.frac (-987420090867) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-987420090887 : Int) * (1099511627776 : Int) = (-987420090887 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) = N3.frac (-987420090887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-987420090867 : Int) * (1099511627776 : Int) = (-987420090867 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) = N3.frac (-987420090867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082E2AtanValue.lo = N3.frac (1629813032753) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082E2AtanValue.hi = N3.frac (1629813032755) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-987420090887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2086931718663 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2086931718663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2029341675339595178449 : Int) * (-2086931718663 : Int) * (5498917481673469811068114042880000 : Int) = (-4235097510270913129935239748693687 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4235097510270913129935239748693687) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1629813032753 : Int) * (8592058565114796579793928192 : Int) = (458503735325655246075234375 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.lo) = N3.frac (458503735325655246075234375) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4235097510270913129935239748693687 : Int) * 8592058565114796579793928192 + (458503735325655246075234375 : Int) * 5498917481673469811068114042880000) * (5498917481673469811068114042880000 : Int) = (-3941655119662493772447089748693687 : Int) * 5498917481673469811068114042880000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.lo)) = N3.frac (-3941655119662493772447089748693687) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-987420090867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2086931718643 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2086931718643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2029341675339595178449 : Int) * (-2086931718643 : Int) * (5498917481673469811068114042880000 : Int) = (-4235097510230326296428447845124707 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4235097510230326296428447845124707) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1629813032755 : Int) * (8592058565114796579793928192 : Int) = (458503735326217891883203125 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.hi) = N3.frac (458503735326217891883203125) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4235097510230326296428447845124707 : Int) * 8592058565114796579793928192 + (458503735326217891883203125 : Int) * 5498917481673469811068114042880000) * (5498917481673469811068114042880000 : Int) = (-3941655119621546845623197845124707 : Int) * 5498917481673469811068114042880000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.hi)) = N3.frac (-3941655119621546845623197845124707) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498917481673469811068114042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-788136147014 : Int) * 5498917481673469811068114042880000 ≤ (-3941655119662493772447089748693687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343862280707345246831016975269888 rfl
  have hInt80 : (-3941655119662493772447089748693687 : Int) * 1099511627776 < ((-788136147014 : Int)+1) * 5498917481673469811068114042880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3155055200966124564237097067610111 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.lo))) = N3.frac (-788136147014) 1099511627776 := root129_rdn_cert (-788136147014 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498917481673469811068114042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-788136147005 : Int)-1) * 5498917481673469811068114042880000 < (-3941655119621546845623197845124707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3374144591881731338882528332218367 rfl
  have hInt84 : (-3941655119621546845623197845124707 : Int) * 1099511627776 ≤ (-788136147005 : Int) * 5498917481673469811068114042880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2124772889791738472185585710661632 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.hi))) = N3.frac (-788136147005) 1099511627776 := root129_rup_cert (-788136147005 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082E2.g.lo = N3.frac (-394068073507) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-788136147014 : Int) * 549755813888 = (-394068073507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.lo))) = q11EdgeS000G020082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082E2.g.hi = N3.frac (-788136147005) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-788136147005 : Int) * 1099511627776 = (-788136147005 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E2AtanValue.hi))) = q11EdgeS000G020082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082E2.l.lo = N3.frac (-987420090887) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-987420090887 : Int) * 1099511627776 = (-987420090887 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.lo) = q11EdgeS000G020082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082E2.l.hi = N3.frac (-987420090867) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-987420090867 : Int) * 1099511627776 = (-987420090867 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E2LogValue.hi) = q11EdgeS000G020082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082E2.a.lo = N3.frac (1629813032753) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1629813032753 : Int) * 1099511627776 = (1629813032753 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082E2AtanValue.lo = q11EdgeS000G020082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082E2.a.hi = N3.frac (1629813032755) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1629813032755 : Int) * 1099511627776 = (1629813032755 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082E2AtanValue.hi = q11EdgeS000G020082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082E2_exact : edge (q11EdgeS000G020082X - 2) q11EdgeS000G020082Y = q11EdgeS000G020082E2 := by
  rw [q11EdgeS000G020082E2U_exact]
  exact q11EdgeS000G020082E2AtU_exact

end Li2Lean.P0.Q11Data
end
